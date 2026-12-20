"""Shared ELF, Mach-O, COFF, archive, and Lean CodeImage helpers for lantern artifact checks."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_registration as reg_mod  # noqa: E402

ROOT = reg_mod.ROOT
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
PRESETS = ("mainnet", "minimal")
OSES = {
    "x86_64": ("linux", "windows", "macos"),
    "arm64": ("linux", "windows", "macos"),
    "riscv64": ("linux",),
}
ENTRY_NAMES = {"_start", "main", "mainCRTStartup"}

# ELF relocation types
R_X86_64_PC32 = 2
R_X86_64_PLT32 = 4

R_AARCH64_ADR_PREL_PG_HI21 = 275
R_AARCH64_ADD_ABS_LO12_NC = 277
R_AARCH64_CALL26 = 283

R_RISCV_BRANCH = 16
R_RISCV_JAL = 17
R_RISCV_CALL_PLT = 19
R_RISCV_PCREL_HI20 = 23
R_RISCV_PCREL_LO12_I = 24
R_RISCV_RVC_BRANCH = 44
R_RISCV_RVC_JUMP = 45
R_RISCV_ALIGN = 43
R_RISCV_RELAX = 51

# Mach-O relocation types
X86_64_RELOC_SIGNED = 1
X86_64_RELOC_BRANCH = 2
X86_64_RELOC_GOT_LOAD = 3
X86_64_RELOC_GOT = 4

ARM64_RELOC_BRANCH26 = 2
ARM64_RELOC_PAGE21 = 3
ARM64_RELOC_PAGEOFF12 = 4
ARM64_RELOC_GOT_LOAD_PAGE21 = 5
ARM64_RELOC_GOT_LOAD_PAGEOFF12 = 6

# COFF relocation types
IMAGE_REL_AMD64_REL32 = 4
IMAGE_REL_ARM64_BRANCH26 = 3
IMAGE_REL_ARM64_PAGEBASE_REL21 = 4
IMAGE_REL_ARM64_PAGEOFFSET_12A = 6

# These existing Lean image modules serialize the inverted names produced by
# the previous ELF decoder. Keep their checked-in strings stable for proofs
# that refer to them. The exception applies only to Lean image I/O.
# Remove a function from this frozen set when its image and proof migrate.
_LEGACY_RISCV_COMPRESSED_IMAGES = frozenset({
    "lantern_all_zero",
    "lantern_base64url",
    "lantern_compute_fork_version",
    "lantern_compute_max_data_column_sidecar_size",
    "lantern_compute_max_request_blob_sidecars",
    "lantern_compute_max_request_data_column_sidecars",
    "lantern_compute_start_slot_at_epoch",
    "lantern_compute_subnet_for_blob_sidecar",
    "lantern_copy",
    "lantern_get_active_validator_indices",
    "lantern_get_balance_after_withdrawals",
    "lantern_get_blob_parameters",
    "lantern_get_block_root",
    "lantern_get_builder_balance_after_withdrawals",
    "lantern_get_committee_indices",
    "lantern_get_index_for_new_builder",
    "lantern_get_max_effective_balance",
    "lantern_get_max_payload_gas_limit",
    "lantern_get_pending_balance_to_withdraw",
    "lantern_get_pending_balance_to_withdraw_for_builder",
    "lantern_get_set_bit_count",
    "lantern_get_total_active_balance",
    "lantern_get_total_balance",
    "lantern_get_validator_churn_limit",
    "lantern_integer_squareroot",
    "lantern_is_current_or_next_slot",
    "lantern_is_current_or_previous_epoch",
    "lantern_is_eligible_for_partial_withdrawals",
    "lantern_is_gas_limit_target_compatible",
    "lantern_is_proposer_equivocation",
    "lantern_is_slashable_attestation_data",
    "lantern_is_slashable_validator",
    "lantern_is_valid_dependent_root",
    "lantern_is_valid_genesis_state",
    "lantern_max_compressed_len",
    "lantern_max_message_size",
    "lantern_on_tick_per_slot",
    "lantern_update_next_withdrawal_builder_index",
    "lantern_update_next_withdrawal_index",
    "lantern_update_next_withdrawal_validator_index",
    "lantern_zero",
})

_RISCV_COMPRESSED_NAME_SWAP = {
    "R_RISCV_RVC_BRANCH": "R_RISCV_RVC_JUMP",
    "R_RISCV_RVC_JUMP": "R_RISCV_RVC_BRANCH",
}

A64_BL_OPCODE = 0x94000000
A64_B_OPCODE = 0x14000000


class ArtifactError(ValueError):
    """Raised when an object, archive, or Lean CodeImage fails verification."""


def require(cond, msg):
    if not cond:
        raise ArtifactError(msg)


def chunk(data, start, length):
    require(0 <= start <= len(data) and 0 <= length <= len(data) - start, "out-of-file range")
    return data[start:start + length]


def unpack(fmt, data, offset):
    return struct.unpack(fmt, chunk(data, offset, struct.calcsize(fmt)))


def cstring(data, offset):
    require(0 <= offset < len(data), "invalid string offset")
    end = data.find(b"\0", offset)
    require(end >= 0, "unterminated string")
    return data[offset:end].decode("ascii", errors="replace")


def validate_riscv_compressed_relocation(data, offset, kind):
    """Match a canonical compressed ELF relocation with its RV64GC opcode."""
    if kind not in _RISCV_COMPRESSED_NAME_SWAP:
        return
    require(offset % 2 == 0, f"unaligned {kind} at 0x{offset:x}")
    word, = unpack("<H", data, offset)
    opcode = word & 0xe003
    if kind == "R_RISCV_RVC_BRANCH":
        require(opcode in (0xc001, 0xe001),
                f"{kind} at 0x{offset:x}: expected C.BEQZ or C.BNEZ, got 0x{word:04x}")
    else:
        require(opcode == 0xa001, f"{kind} at 0x{offset:x}: expected C.J, got 0x{word:04x}")


def _image_reloc_spelling(isa, fn_name, kind):
    """Translate legacy Lean spelling in either direction at the image boundary."""
    if isa == "riscv64" and fn_name in _LEGACY_RISCV_COMPRESSED_IMAGES:
        return _RISCV_COMPRESSED_NAME_SWAP.get(kind, kind)
    return kind


# Temporary labels on the pointer-ABI SHA length table are omitted by
# ELF/COFF assemblers. Recover the label only at the corresponding bytes in
# the complete, unique, aligned table. Each OS's relocation is checked first.
_SHA_LENGTHS = (8, 16, 32, 33, 37, 40, 48, 64, 96)
_SHA_LENGTH_TABLE = struct.pack("<9Q", *_SHA_LENGTHS)
_SHA_LENGTH_PREFIX = ".Lsha256_length_"


def _sha_length_slots(rodata, relocated_offsets):
    base = rodata.find(_SHA_LENGTH_TABLE)
    if base < 0 or base % 8 or rodata.find(_SHA_LENGTH_TABLE, base + 1) >= 0:
        return {}
    end = base + len(_SHA_LENGTH_TABLE)
    if any(base - 7 <= off < end for off in relocated_offsets):
        return {}
    return {base + 8 * i: f"{_SHA_LENGTH_PREFIX}{n}" for i, n in enumerate(_SHA_LENGTHS)}


def _sha_length_operand(isa, text, offset, kind):
    if isa == "x86_64":
        return (
            kind in ("PC32", "REL32", "SIGNED")
            and 3 <= offset <= len(text) - 4
            and text[offset - 3:offset] == b"\x48\x8d\x35"
        )
    if isa == "arm64" and offset % 4 == 0 and 0 <= offset <= len(text) - 4:
        word, = unpack("<I", text, offset)
        if kind in ("ADR_PG_HI21", "PAGEBASE_REL21", "PAGE21"):
            return word & 0x9f00001f == 0x90000001
        if kind in ("ADD_LO12", "PAGEOFFSET_12A", "PAGEOFF12"):
            return word & 0xffc003ff == 0x91000021
    return False


def is_function_name(name):
    return name.startswith("lantern_") or name in ENTRY_NAMES


@dataclass
class FuncSym:
    name: str
    offset: int
    size: int | None
    exported: bool


@dataclass
class RawReloc:
    offset: int
    kind: str
    target: str
    addend: int = 0
    section_target: str | None = None


@dataclass
class ObjectFile:
    os_name: str
    isa: str
    fmt: str
    text: bytes
    text_align: int
    functions: dict[str, FuncSym]
    func_by_offset: dict[int, list[str]]
    text_labels: dict[str, int]
    rodata_symbols: dict[int, list[str]]
    rodata_by_name: dict[str, int]
    relocations: list[RawReloc]


# ------------------------------------------------------------------ Archives

def parse_archive(data):
    """Parse a static `.a` archive (GNU longnames and BSD/Mach-O `#1/<n>`)."""
    require(data.startswith(b"!<arch>\n"), "expected static archive")
    offset = 8
    longnames = b""
    members = []
    while offset < len(data):
        header = chunk(data, offset, 60)
        require(header[58:60] == b"`\n", "invalid archive header")
        size = int(header[48:58].decode("ascii").strip())
        body = chunk(data, offset + 60, size)
        raw_name = header[:16].decode("ascii", errors="replace")
        if raw_name.startswith("//"):
            longnames = body
        elif raw_name.startswith("#1/"):
            name_len = int(raw_name[3:].strip())
            name = body[:name_len].rstrip(b"\0").decode("ascii", errors="replace")
            body = body[name_len:]
            if name not in ("__.SYMDEF", "__.SYMDEF SORTED"):
                members.append((name, body))
        else:
            name = raw_name.strip()
            if name not in ("/", "//", "/SYM64/"):
                if name.startswith("/") and name[1:].isdigit() and longnames:
                    name_off = int(name[1:])
                    end = longnames.find(b"/\n", name_off)
                    if end < 0:
                        end = longnames.find(b"\n", name_off)
                    if end < 0:
                        end = longnames.find(b"\0", name_off)
                    name = longnames[name_off:end].decode("ascii", errors="replace")
                else:
                    name = name.rstrip("/")
                members.append((name, body))
        offset += 60 + size + (size & 1)
    result = {}
    for name, body in members:
        require(name not in result, f"duplicate archive member: {name}")
        result[name] = body
    return result


# ------------------------------------------------------------------ ELF64

def parse_elf(data, os_name, isa):
    require(data[:7] == b"\x7fELF\x02\x01\x01", "expected little-endian ELF64")
    e_type, e_machine = unpack("<HH", data, 16)
    expected_machine = {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa]
    require(e_type == 1 and e_machine == expected_machine, f"expected ELF64 ET_REL for {isa}")
    shoff, = unpack("<Q", data, 40)
    shentsize, shnum, shstrndx = unpack("<HHH", data, 58)
    require(shentsize == 64 and 0 < shstrndx < shnum, "invalid ELF section table")
    sections = [unpack("<IIQQQQIIQQ", data, shoff + i * shentsize) for i in range(shnum)]
    shstr = chunk(data, sections[shstrndx][4], sections[shstrndx][5])
    by_name = {}
    for i, sec in enumerate(sections):
        by_name[cstring(shstr, sec[0])] = (i, sec)

    require(".text" in by_name and ".symtab" in by_name, "missing ELF .text or .symtab")
    text_idx, text_sec = by_name[".text"]
    text_align = text_sec[8]
    text_bytes = chunk(data, text_sec[4], text_sec[5])
    rodata_idx = by_name[".rodata"][0] if ".rodata" in by_name else -1

    length_slots = {}
    if isa in ("x86_64", "arm64") and rodata_idx >= 0:
        rodata = sections[rodata_idx]
        if rodata[2] & 3 == 2 and rodata[8] >= 8:
            offsets = []
            for section in sections:
                if section[1] in (4, 9) and section[7] == rodata_idx:
                    stride = 24 if section[1] == 4 else 16
                    require(section[9] == stride, "invalid ELF read-only relocation table")
                    offsets.extend(unpack("<Q", data, i)[0]
                                   for i in range(section[4], section[4] + section[5], stride))
            length_slots = _sha_length_slots(chunk(data, rodata[4], rodata[5]), offsets)

    sym_idx, symtab = by_name[".symtab"]
    strtab_sec = sections[symtab[6]]
    strtab = chunk(data, strtab_sec[4], strtab_sec[5])

    raw_syms = []
    text_labels = {}
    rodata_symbols = {}
    rodata_by_name = {}
    func_candidates = []  # (name, offset, size, exported)
    for off in range(symtab[4], symtab[4] + symtab[5], 24):
        st_name, st_info, st_other, st_shndx, st_value, st_size = unpack("<IBBHQQ", data, off)
        name = cstring(strtab, st_name)
        bind = st_info >> 4
        stype = st_info & 0xF
        raw_syms.append((name, bind, stype, st_shndx, st_value, st_size))
        if st_shndx == text_idx and name:
            text_labels[name] = st_value
            if stype == 2 or name in ENTRY_NAMES:
                if is_function_name(name):
                    func_candidates.append((name, st_value, st_size if st_size > 0 else None, bind == 1))
        elif st_shndx == rodata_idx and name and stype != 3:
            rodata_symbols.setdefault(st_value, []).append(name)
            rodata_by_name[name] = st_value

    functions, func_by_offset = _normalize_elf_functions(func_candidates, text_bytes, isa)

    relocations = []
    if ".rela.text" in by_name:
        _, rela = by_name[".rela.text"]
        require(rela[6] == sym_idx and rela[7] == text_idx and rela[9] == 24, "invalid ELF .rela.text")
        elf_kinds = {
            "x86_64": {R_X86_64_PC32: "PC32", R_X86_64_PLT32: "PLT32"},
            "arm64": {
                R_AARCH64_ADR_PREL_PG_HI21: "ADR_PG_HI21",
                R_AARCH64_ADD_ABS_LO12_NC: "ADD_LO12",
                R_AARCH64_CALL26: "CALL26",
            },
            "riscv64": {
                R_RISCV_BRANCH: "R_RISCV_BRANCH",
                R_RISCV_JAL: "R_RISCV_JAL",
                R_RISCV_CALL_PLT: "R_RISCV_CALL_PLT",
                R_RISCV_PCREL_HI20: "R_RISCV_PCREL_HI20",
                R_RISCV_PCREL_LO12_I: "R_RISCV_PCREL_LO12_I",
                R_RISCV_RVC_JUMP: "R_RISCV_RVC_JUMP",
                R_RISCV_RVC_BRANCH: "R_RISCV_RVC_BRANCH",
                R_RISCV_ALIGN: "R_RISCV_ALIGN",
                R_RISCV_RELAX: "R_RISCV_RELAX",
            },
        }[isa]
        for off in range(rela[4], rela[4] + rela[5], 24):
            r_off, r_info, r_addend = unpack("<QQq", data, off)
            sym_i = r_info >> 32
            rtype = r_info & 0xFFFFFFFF
            kind = elf_kinds.get(rtype)
            require(kind is not None, f"unsupported ELF relocation type {rtype} at 0x{r_off:x}")
            if isa == "riscv64":
                validate_riscv_compressed_relocation(text_bytes, r_off, kind)
            sname, _, stype, sshndx, sval, _ = raw_syms[sym_i]
            sec_target = None
            target = sname
            if stype == 3 or sshndx == rodata_idx and not sname:
                sec_name = cstring(shstr, sections[sshndx][0]) if 0 < sshndx < len(sections) else ""
                if sec_name == ".rodata":
                    sec_target = ".rodata"
                    # On ARM64/RISC-V, addend equals the .rodata symbol offset directly.
                    # On x86_64, PC32 addend is typically sym_offset - 4.
                    probe = r_addend + 4 if isa == "x86_64" else r_addend
                    if probe in rodata_symbols:
                        target = sorted(rodata_symbols[probe], key=lambda n: (n.endswith("_end"), n))[0]
                    elif r_addend in rodata_symbols:
                        target = sorted(rodata_symbols[r_addend], key=lambda n: (n.endswith("_end"), n))[0]
                    else:
                        target = f".rodata+0x{r_addend:x}"
                elif sec_name == ".text":
                    target = f".text+0x{r_addend:x}"
                else:
                    target = sec_name or "*ABS*"
            elif not target:
                target = "*ABS*"
            if sshndx == rodata_idx and isa in ("x86_64", "arm64"):
                adjustment = 4 if isa == "x86_64" else 0
                length = length_slots.get(sval + r_addend + adjustment)
                if length and _sha_length_operand(isa, text_bytes, r_off, kind):
                    require(not sname.startswith(_SHA_LENGTH_PREFIX) or length == sname,
                            f"ELF SHA length identity disagrees with symbol {sname}")
                    target = length
            relocations.append(RawReloc(r_off, kind, target, r_addend, sec_target))

    relocations.sort(key=lambda r: (r.offset, r.kind))
    return ObjectFile(os_name, isa, "elf", text_bytes, text_align, functions, func_by_offset,
                      text_labels, rodata_symbols, rodata_by_name, relocations)


def _normalize_elf_functions(func_candidates, text_bytes, isa):
    """Build function table; on SPEC_FUNCTION, prefer local `lantern_<name>` start/size."""
    functions = {}
    fork_re = re.compile(r"^lantern_(?:%s)_(.+)$" % "|".join(FORKS))
    local_map = {}
    global_map = {}
    for name, off, size, exported in func_candidates:
        if not exported and name.startswith("lantern_"):
            local_map[name] = (off, size)
        else:
            global_map[name] = (off, size, exported)

    # First register local functions; check if a matching fork export shares the routine.
    for name, (off, size) in local_map.items():
        if size is None:
            size = _infer_span_size(off, [c[1] for c in func_candidates], len(text_bytes))
        functions[name] = FuncSym(name, off, size, False)
        func_base = name[len("lantern_"):]
        for fk in FORKS:
            fork_name = f"lantern_{fk}_{func_base}"
            if fork_name in global_map:
                goff, gsize, _ = global_map[fork_name]
                # On x86_64/arm64 goff == off. On riscv64, R_RISCV_ALIGN NOPs may sit between goff and off.
                require(goff <= off and (goff == off or isa == "riscv64"),
                        f"fork label {fork_name} offset mismatch (0x{goff:x} vs 0x{off:x})")
                functions[name] = FuncSym(name, off, size, True)
                functions[fork_name] = FuncSym(fork_name, off, size, True)

    for name, (off, size, exported) in global_map.items():
        if name in functions:
            continue
        if size is None:
            size = _infer_span_size(off, [c[1] for c in func_candidates], len(text_bytes))
        functions[name] = FuncSym(name, off, size, exported)

    func_by_offset = {}
    for name, sym in functions.items():
        func_by_offset.setdefault(sym.offset, []).append(name)
    return functions, func_by_offset


def _infer_span_size(off, all_offsets, text_len):
    later = [o for o in all_offsets if o > off]
    return (min(later) if later else text_len) - off


# ------------------------------------------------------------------ Mach-O 64

def parse_macho(data, os_name, isa):
    magic, cputype, _, filetype, ncmds, _, _, _ = unpack("<8I", data, 0)
    expected_cpu = {"x86_64": 0x01000007, "arm64": 0x0100000C}[isa]
    require(magic == 0xFEEDFACF and cputype == expected_cpu and filetype == 1,
            f"expected 64-bit Mach-O object for {isa}")
    offset = 32
    sec_index = 0
    sections = {}
    raw_syms = []
    for _ in range(ncmds):
        cmd, cmdsize = unpack("<II", data, offset)
        if cmd == 0x19:  # LC_SEGMENT_64
            nsects, = unpack("<I", data, offset + 64)
            for j in range(nsects):
                sec = unpack("<16s16sQQ8I", data, offset + 72 + j * 80)
                sec_index += 1
                sections[sec[0].rstrip(b"\0")] = (sec_index, sec)
        elif cmd == 0x2:  # LC_SYMTAB
            symoff, nsyms, stroff, strsize = unpack("<4I", data, offset + 8)
            strings = chunk(data, stroff, strsize)
            for i in range(nsyms):
                n_strx, n_type, n_sect, n_desc, n_value = unpack("<IBBHQ", data, symoff + 16 * i)
                raw_syms.append((cstring(strings, n_strx), n_type, n_sect, n_value))
        offset += cmdsize

    require(b"__text" in sections, "missing Mach-O __text section")
    text_idx, text_sec = sections[b"__text"]
    text_align = 1 << text_sec[5]
    text_bytes = chunk(data, text_sec[4], text_sec[3])

    text_labels = {}
    func_starts = []
    for raw_name, n_type, n_sect, n_value in raw_syms:
        if n_sect == text_idx and (n_type & 0x0E) == 0x0E and raw_name:
            plain = raw_name[1:] if raw_name.startswith("_") else raw_name
            text_labels[plain] = n_value
            if is_function_name(plain):
                func_starts.append((n_value, plain, (n_type & 1) == 1))

    functions, func_by_offset = _build_unsized_functions(func_starts, text_bytes, isa)

    macho_kinds = {
        "x86_64": {
            X86_64_RELOC_SIGNED: "SIGNED",
            X86_64_RELOC_BRANCH: "BRANCH",
            X86_64_RELOC_GOT_LOAD: "GOT_LOAD",
            X86_64_RELOC_GOT: "GOT",
        },
        "arm64": {
            ARM64_RELOC_BRANCH26: "BRANCH26",
            ARM64_RELOC_PAGE21: "PAGE21",
            ARM64_RELOC_PAGEOFF12: "PAGEOFF12",
            ARM64_RELOC_GOT_LOAD_PAGE21: "GOT_PAGE21",
            ARM64_RELOC_GOT_LOAD_PAGEOFF12: "GOT_PAGEOFF12",
        },
    }[isa]

    length_slots = {}
    const_idx, const = sections.get(b"__const", (None, None))
    if const and const[1].rstrip(b"\0") == b"__TEXT" and const[5] >= 3:
        offsets = [unpack("<I", data, const[6] + 8 * i)[0] for i in range(const[7])]
        length_slots = _sha_length_slots(chunk(data, const[4], const[3]), offsets)

    relocations = []
    reloff, nreloc = text_sec[6], text_sec[7]
    for i in range(nreloc):
        r_addr, r_info = unpack("<iI", data, reloff + 8 * i)
        require((r_addr & 0x80000000) == 0, "scattered Mach-O relocation unsupported")
        symnum = r_info & 0xFFFFFF
        extern = (r_info >> 27) & 1
        rtype = r_info >> 28
        kind = macho_kinds.get(rtype)
        require(kind is not None, f"unsupported Mach-O relocation type {rtype} at 0x{r_addr:x}")
        if extern:
            target, _, target_idx, target_addr = raw_syms[symnum]
            if target.startswith("_"):
                target = target[1:]
            if target.startswith(_SHA_LENGTH_PREFIX):
                require(const is not None and target_idx == const_idx
                        and length_slots.get(target_addr - const[2]) == target
                        and _sha_length_operand(isa, text_bytes, r_addr, kind),
                        f"Mach-O SHA length relocation does not bind {target} in __TEXT,__const")
                word, = unpack("<I", text_bytes, r_addr)
                pc_rel, mask = {
                    "SIGNED": (True, 0xFFFFFFFF),
                    "PAGE21": (True, 0x60FFFFE0),
                    "PAGEOFF12": (False, 0x003FFC00),
                }[kind]
                require(bool(r_info & (1 << 24)) == pc_rel and (r_info >> 25) & 3 == 2
                        and word & mask == 0,
                        f"Mach-O SHA length relocation at 0x{r_addr:x} has an invalid addend or width")
        else:
            target = f".section_{symnum}"
        relocations.append(RawReloc(r_addr, kind, target, 0))

    relocations.sort(key=lambda r: (r.offset, r.kind))
    return ObjectFile(os_name, isa, "macho", text_bytes, text_align, functions, func_by_offset,
                      text_labels, {}, {}, relocations)


# ------------------------------------------------------------------ PE/COFF

def parse_coff(data, os_name, isa):
    machine, nsects, _, sym_ptr, nsyms, opt_size, _ = unpack("<HHIIIHH", data, 0)
    expected_machine = {"x86_64": 0x8664, "arm64": 0xAA64}[isa]
    require(machine == expected_machine and opt_size == 0, f"expected COFF object for {isa}")

    sections = {}
    for i in range(nsects):
        sec = unpack("<8s6I2HI", data, 20 + 40 * i)
        sections[sec[0].rstrip(b"\0")] = (i + 1, sec)

    require(b".text" in sections, "missing COFF .text section")
    text_idx, text_sec = sections[b".text"]
    chars = text_sec[9]
    align_bits = (chars >> 20) & 0xF
    text_align = 1 << (align_bits - 1) if align_bits else 16
    text_bytes = chunk(data, text_sec[4], text_sec[3])

    str_ptr = sym_ptr + 18 * nsyms
    str_size, = unpack("<I", data, str_ptr)
    strings = chunk(data, str_ptr, str_size)

    rdata_idx, rdata = sections.get(b".rdata", (None, None))
    length_slots = {}
    if rdata and rdata[9] & 0xC0000000 == 0x40000000 and (rdata[9] >> 20) & 0xF >= 4:
        require(not (rdata[7] == 0xFFFF and rdata[9] & 0x01000000),
                "unsupported COFF read-only relocation overflow table")
        offsets = [unpack("<I", data, rdata[5] + 10 * i)[0] for i in range(rdata[7])]
        length_slots = _sha_length_slots(chunk(data, rdata[4], rdata[3]), offsets)

    sym_table = {}
    text_labels = {}
    func_starts = []
    i = 0
    while i < nsyms:
        raw_name, val, secnum, sym_type, sclass, naux = unpack("<8sIhHBB", data, sym_ptr + 18 * i)
        if raw_name[:4] == b"\0\0\0\0":
            name = cstring(strings, struct.unpack("<I", raw_name[4:])[0])
        else:
            name = raw_name.rstrip(b"\0").decode("ascii", errors="replace")
        sym_table[i] = (name, secnum, val)
        if secnum == text_idx and name:
            text_labels[name] = val
            if (sym_type == 0x20 or name in ENTRY_NAMES) and is_function_name(name):
                func_starts.append((val, name, sclass == 2))
        i += 1 + naux

    functions, func_by_offset = _build_unsized_functions(func_starts, text_bytes, isa)

    coff_kinds = {
        "x86_64": {IMAGE_REL_AMD64_REL32: "REL32"},
        "arm64": {
            IMAGE_REL_ARM64_BRANCH26: "BRANCH26",
            IMAGE_REL_ARM64_PAGEBASE_REL21: "PAGEBASE_REL21",
            IMAGE_REL_ARM64_PAGEOFFSET_12A: "PAGEOFFSET_12A",
        },
    }[isa]

    rel_ptr = text_sec[5]
    nreloc = text_sec[7]
    start_idx = 0
    if nreloc == 0xFFFF and (chars & 0x01000000):
        nreloc, _, _ = unpack("<IIH", data, rel_ptr)
        start_idx = 1
    relocations = []
    raw_relocations = [unpack("<IIH", data, rel_ptr + 10 * j) for j in range(start_idx, nreloc)]
    reloc_at = {off: (sym, typ) for off, sym, typ in raw_relocations}
    for r_addr, r_sym, r_type in raw_relocations:
        kind = coff_kinds.get(r_type)
        require(kind is not None, f"unsupported COFF relocation type {r_type} at 0x{r_addr:x}")
        target, target_idx, target_offset = sym_table[r_sym]
        if target_idx == rdata_idx and _sha_length_operand(isa, text_bytes, r_addr, kind):
            addend = None
            if isa == "x86_64":
                addend, = unpack("<i", text_bytes, r_addr)
            else:
                hi_off = r_addr if kind == "PAGEBASE_REL21" else r_addr - 4
                lo_off = hi_off + 4
                pair = (reloc_at.get(hi_off), reloc_at.get(lo_off))
                if (pair == ((r_sym, IMAGE_REL_ARM64_PAGEBASE_REL21),
                             (r_sym, IMAGE_REL_ARM64_PAGEOFFSET_12A))
                    and _sha_length_operand(isa, text_bytes, hi_off, "PAGEBASE_REL21")
                    and _sha_length_operand(isa, text_bytes, lo_off, "PAGEOFFSET_12A")):
                    hi, = unpack("<I", text_bytes, hi_off)
                    lo, = unpack("<I", text_bytes, lo_off)
                    # COFF embeds the unscaled signed addend in ADRP's imm21.
                    embedded = ((hi >> 29) & 3) | (((hi >> 5) & 0x7FFFF) << 2)
                    signed = embedded - (1 << 21) if embedded & (1 << 20) else embedded
                    if (lo >> 10) & 0xFFF == signed & 0xFFF:
                        addend = signed
            length = length_slots.get(target_offset + addend) if addend is not None else None
            if length:
                require(not target.startswith(_SHA_LENGTH_PREFIX) or length == target,
                        f"COFF SHA length identity disagrees with symbol {target}")
                target = length
        relocations.append(RawReloc(r_addr, kind, target, 0))

    relocations.sort(key=lambda r: (r.offset, r.kind))
    return ObjectFile(os_name, isa, "coff", text_bytes, text_align, functions, func_by_offset,
                      text_labels, {}, {}, relocations)


def _build_unsized_functions(func_starts, text_bytes, isa):
    """Build function table for Mach-O / COFF using next function offset as span end."""
    unique_offsets = sorted({off for off, _, _ in func_starts})
    next_off = {}
    for idx, off in enumerate(unique_offsets):
        next_off[off] = unique_offsets[idx + 1] if idx + 1 < len(unique_offsets) else len(text_bytes)
    functions = {}
    for off, name, exported in func_starts:
        span_end = next_off[off]
        trimmed_end = _trim_alignment_padding(text_bytes, off, span_end, isa)
        prev = functions.get(name)
        functions[name] = FuncSym(name, off, trimmed_end - off, exported or (prev.exported if prev else False))
    func_by_offset = {}
    for name, sym in functions.items():
        func_by_offset.setdefault(sym.offset, []).append(name)
    return functions, func_by_offset


def _trim_alignment_padding(text, start, end, isa):
    """Trim trailing `.p2align 4` NOP / INT3 / zero padding from Mach-O or COFF spans."""
    if isa == "arm64":
        while end - start >= 4 and text[end - 4:end] == b"\x1f\x20\x03\xd5":
            end -= 4
        return end
    if isa == "x86_64":
        # Common Clang/LLVM x86_64 `.p2align 4` multi-byte NOP encodings and INT3/NOP.
        nops = (
            b"\x90",
            b"\x66\x90",
            b"\x0f\x1f\x00",
            b"\x0f\x1f\x40\x00",
            b"\x0f\x1f\x44\x00\x00",
            b"\x66\x0f\x1f\x44\x00\x00",
            b"\x0f\x1f\x80\x00\x00\x00\x00",
            b"\x0f\x1f\x84\x00\x00\x00\x00\x00",
            b"\x66\x0f\x1f\x84\x00\x00\x00\x00\x00",
            b"\x66\x2e\x0f\x1f\x84\x00\x00\x00\x00\x00",
            b"\x66\x66\x2e\x0f\x1f\x84\x00\x00\x00\x00\x00",
            b"\x66\x66\x66\x2e\x0f\x1f\x84\x00\x00\x00\x00\x00",
            b"\x66\x66\x66\x66\x2e\x0f\x1f\x84\x00\x00\x00\x00\x00",
            b"\x66\x66\x66\x66\x66\x2e\x0f\x1f\x84\x00\x00\x00\x00\x00",
            b"\x66\x66\x66\x66\x66\x66\x2e\x0f\x1f\x84\x00\x00\x00\x00\x00",
        )
        # Note: a function ending in RET (0xc3) might be padded with one or more NOPs up to 16-byte boundary.
        # Only strip when the trailing bytes at `end` align `end` to 16 bytes and match a known `.p2align` NOP.
        if end % 16 == 0 or end == len(text):
            changed = True
            while changed:
                changed = False
                for pat in sorted(nops, key=len, reverse=True):
                    if end - start >= len(pat) and text[end - len(pat):end] == pat:
                        # Avoid stripping a meaningful instruction if not preceded by RET/JMP/UD2 or if alignment wasn't <16
                        if end % 16 == 0 or (end - start) > len(pat):
                            end -= len(pat)
                            changed = True
                            break
        return end
    return end


def parse_object(data, os_name, isa):
    if data.startswith(b"\x7fELF"):
        return parse_elf(data, os_name, isa)
    if data.startswith(b"\xCF\xFA\xED\xFE"):
        return parse_macho(data, os_name, isa)
    return parse_coff(data, os_name, isa)


# ------------------------------------------------------------------ Normalization

@dataclass
class NormalizedSlice:
    bytes: bytes
    relocations: list[tuple[int, str, str]]  # (offset_in_fn, target, kind)
    span: int


def _normalize_target_symbol(target, fn_start, fn_end, obj):
    """Normalize a relocation target symbol name."""
    if target.startswith("_lantern_"):
        target = target[1:]
    if obj.isa == "riscv64" and target in obj.text_labels:
        tval = obj.text_labels[target]
        if target.startswith((".L", "ltmp")) and fn_start <= tval <= fn_end:
            return f".local+0x{tval - fn_start:x}"
    return target


def normalize_slice(obj, fn_name, ref_reloc_offsets=None, expected_len=None):
    """Extract & normalize a single function's bytes and relocations from `obj`.

    For x86_64 and arm64:
    - All relocation immediate fields are zeroed so Linux, Windows, and macOS
      produce identical canonical bytes.
    - When `ref_reloc_offsets` is supplied (e.g., from COFF on core functions),
      any local call on ELF/Mach-O that was resolved inline without a relocation
      entry is checked to decode cleanly to the exact target symbol offset and
      also normalized to zero.
    """
    require(fn_name in obj.functions, f"{obj.os_name}-{obj.isa}: missing symbol {fn_name}")
    sym = obj.functions[fn_name]
    start = sym.offset
    size = expected_len if expected_len is not None else sym.size
    require(size is not None and size > 0, f"{fn_name}: zero or unknown function size")
    end = start + size
    require(end <= len(obj.text), f"{fn_name}: slice [0x{start:x}, 0x{end:x}) exceeds .text")
    if sym.size is not None and size < sym.size:
        sym_end = start + sym.size
        require(not any(end <= r.offset < sym_end for r in obj.relocations),
                f"{fn_name}: expected length {size} truncates relocation within symbol span {sym.size}")

    raw = bytearray(obj.text[start:end])
    relocs = []
    seen_offs = set()

    ref_by_off = {o: (t, k) for o, t, k in (ref_reloc_offsets or ())}

    for r in obj.relocations:
        if not (start <= r.offset < end):
            continue
        rel_off = r.offset - start
        if r.kind == "R_RISCV_RELAX":
            # Keep record alongside its paired CALL_PLT / PCREL, or omit?
            # Record R_RISCV_CALL_PLT / PCREL / BRANCH / JAL / RVC_*; skip bare R_RISCV_RELAX noise
            # unless checking exact ELF relocs separately. Actually skip R_RISCV_RELAX in normalized
            # list since it occupies the exact same offset as CALL_PLT/PCREL_HI20/LO12_I.
            continue
        require(r.kind != "R_RISCV_ALIGN", f"{fn_name}: unexpected R_RISCV_ALIGN inside function")
        target = _normalize_target_symbol(r.target, start, end, obj)
        # On AArch64 the ELF mapping symbol at the cache table can win
        # symbol lookup. Require the section addend to equal the table offset.
        if (fn_name in ("lantern_state_cache_size", "lantern_state_cache_init")
                and obj.isa == "arm64" and obj.os_name == "linux" and target == "$d"
                and r.section_target == ".rodata" and r.kind in ("ADR_PG_HI21", "ADD_LO12")):
            require(obj.rodata_by_name.get("state_cache_trees") == r.addend,
                    f"{fn_name}: wrong cache table addend at {rel_off:#x}")
            target = "state_cache_trees"
        # On AArch64 the ELF mapping symbol at the state copy table can win
        # symbol lookup. Require the section addend to equal the table offset.
        if (fn_name in {"lantern_beacon_state_copy_size", "lantern_beacon_state_copy"}
                and obj.isa == "arm64" and obj.os_name == "linux" and target == "$d"
                and r.section_target == ".rodata" and r.kind in ("ADR_PG_HI21", "ADD_LO12")):
            require(obj.rodata_by_name.get("state_copy_parts") == r.addend,
                    f"{fn_name}: wrong state copy table addend at {rel_off:#x}")
            target = "state_copy_parts"
        # On AArch64 the ELF mapping symbol at the upgrade size table can win
        # symbol lookup. Require the section addend to equal the table offset.
        if (fn_name == "lantern_upgrade_size"
                and obj.isa == "arm64" and obj.os_name == "linux" and target == "$d"
                and r.section_target == ".rodata" and r.kind in ("ADR_PG_HI21", "ADD_LO12")):
            require(obj.rodata_by_name.get("upgrade_size_parts") == r.addend,
                    f"{fn_name}: wrong upgrade size table addend at {rel_off:#x}")
            target = "upgrade_size_parts"
        if (fn_name == "lantern_slots_room"
                and obj.isa == "arm64" and obj.os_name == "linux" and target == "$d"
                and r.section_target == ".rodata" and r.kind in ("ADR_PG_HI21", "ADD_LO12")):
            require(obj.rodata_by_name.get("slots_room_parts") == r.addend,
                    f"{fn_name}: wrong slot budget table addend at {rel_off:#x}")
            target = "slots_room_parts"
        if (fn_name == "lantern_block_room"
                and obj.isa == "arm64" and obj.os_name == "linux" and target == "$d"
                and r.section_target == ".rodata" and r.kind in ("ADR_PG_HI21", "ADD_LO12")):
            require(obj.rodata_by_name.get("block_room_parts") == r.addend,
                    f"{fn_name}: wrong block budget table addend at {rel_off:#x}")
            target = "block_room_parts"
        if r.section_target == ".rodata" and rel_off in ref_by_off:
            exp_t, _ = ref_by_off[rel_off]
            if exp_t in obj.rodata_by_name:
                ro_off = obj.rodata_by_name[exp_t]
                if (obj.isa == "x86_64" and 4 <= ro_off - r.addend <= 8) or (obj.isa != "x86_64" and ro_off == r.addend):
                    target = exp_t
        norm_kind = _canonical_reloc_kind(obj.isa, r.kind)
        if obj.isa == "x86_64":
            require(rel_off + 4 <= len(raw), f"{fn_name}: truncated x86_64 relocation")
            raw[rel_off:rel_off + 4] = b"\x00\x00\x00\x00"
        elif obj.isa == "arm64":
            require(rel_off % 4 == 0 and rel_off + 4 <= len(raw), f"{fn_name}: misaligned arm64 relocation")
            word, = struct.unpack_from("<I", raw, rel_off)
            if norm_kind == "call":
                require((word & 0xFC000000) in (A64_BL_OPCODE, A64_B_OPCODE),
                        f"{fn_name}+0x{rel_off:x}: expected BL/B at branch26 relocation")
                word &= 0xFC000000
            elif norm_kind == "adrp":
                word &= 0x9F00001F
            elif norm_kind == "add_lo12":
                word &= 0xFFC003FF
            struct.pack_into("<I", raw, rel_off, word)
        relocs.append((rel_off, target, norm_kind))
        seen_offs.add(rel_off)

    # Check inline local calls resolved by ELF / Mach-O assemblers when reference offsets are known.
    if ref_reloc_offsets and obj.isa in ("x86_64", "arm64"):
        for rel_off, exp_target, exp_kind in ref_reloc_offsets:
            if rel_off in seen_offs:
                continue
            if obj.isa == "x86_64" and exp_kind == "rel32":
                is_call_jmp = rel_off >= 1 and raw[rel_off - 1] in (0xE8, 0xE9)
                is_rip_lea = rel_off >= 2 and raw[rel_off - 2] == 0x8D and (raw[rel_off - 1] & 0xC7) == 0x05
                require(is_call_jmp or is_rip_lea,
                        f"{obj.os_name}-x86_64 {fn_name}+0x{rel_off:x}: missing relocation and not CALL/JMP/LEA rel32")
                require(rel_off + 4 <= len(raw), f"{obj.os_name}-x86_64 {fn_name}+0x{rel_off:x}: truncated inline rel32")
                disp, = struct.unpack_from("<i", raw, rel_off)
                dest = start + rel_off + 4 + disp
                names = obj.func_by_offset.get(dest, [])
                require(exp_target in names or _matches_fork_alias(exp_target, names) or obj.text_labels.get(exp_target) == dest,
                        f"{obj.os_name}-x86_64 {fn_name}+0x{rel_off:x}: inline ref goes to 0x{dest:x} {names}, expected {exp_target}")
                raw[rel_off:rel_off + 4] = b"\x00\x00\x00\x00"
                relocs.append((rel_off, exp_target, "rel32"))
                seen_offs.add(rel_off)
            elif obj.isa == "arm64" and exp_kind == "call":
                word, = struct.unpack_from("<I", raw, rel_off)
                require((word & 0xFC000000) in (A64_BL_OPCODE, A64_B_OPCODE),
                        f"{obj.os_name}-arm64 {fn_name}+0x{rel_off:x}: missing relocation and not BL/B")
                imm = word & 0x03FFFFFF
                disp = (imm - (1 << 26) if imm & (1 << 25) else imm) * 4
                dest = start + rel_off + disp
                names = obj.func_by_offset.get(dest, [])
                require(exp_target in names or _matches_fork_alias(exp_target, names),
                        f"{obj.os_name}-arm64 {fn_name}+0x{rel_off:x}: inline BL goes to 0x{dest:x} {names}, expected {exp_target}")
                struct.pack_into("<I", raw, rel_off, word & 0xFC000000)
                relocs.append((rel_off, exp_target, "call"))
                seen_offs.add(rel_off)

    relocs.sort()
    return NormalizedSlice(bytes(raw), relocs, size)


def _target_matches_at(obj, dest, exp_target):
    names = obj.func_by_offset.get(dest, [])
    return (
        exp_target in names
        or _matches_fork_alias(exp_target, names)
        or obj.text_labels.get(exp_target) == dest
    )


def verify_x86_64_relaxation(short_obj, fn_name, short_slice, long_slice):
    """Verify `short_slice` (Linux ELF) is a valid x86-64 short-jump relaxation of `long_slice`.

    Handles:
    - `0xEB <rel8>` on ELF vs `0xE9 <rel32>` on COFF/Mach-O (both external relocated and internal)
    - `0x70..0x7F <rel8>` on ELF vs `0x0F 0x80..0x8F <rel32>` on COFF/Mach-O
    - Internal branch displacement shifts caused by intervening relaxed jumps
    - Shifted inline `CALL`/`JMP`/`LEA rel32` references aligned with `long_slice` relocations

    Returns a normalized `NormalizedSlice` for `short_obj` preserving true `rel8` bytes while
    normalizing any aligned `rel32` fields to zero.
    """
    require(short_obj.isa == "x86_64", f"{fn_name}: relaxation check is x86_64-only")
    require(len(short_slice.bytes) < len(long_slice.bytes),
            f"{fn_name}: expected shorter Linux slice ({len(short_slice.bytes)} < {len(long_slice.bytes)})")

    lb = bytearray(short_slice.bytes)
    rb = long_slice.bytes
    lstart = short_obj.functions[fn_name].offset
    lrel = {o: (t, k) for o, t, k in short_slice.relocations}
    rrel = {o: (t, k) for o, t, k in long_slice.relocations}
    new_relocs = list(short_slice.relocations)
    seen_lrel = set(lrel)

    i = 0
    j = 0
    off_map = {}
    branch_checks = []

    while i < len(lb) and j < len(rb):
        off_map[i] = j
        if j in rrel:
            exp_t, exp_k = rrel[j]
            require(exp_k == "rel32", f"{fn_name}: unsupported relaxation reloc kind {exp_k!r} at +0x{j:x}")
            require(i + 4 <= len(lb) and j + 4 <= len(rb), f"{fn_name}: truncated rel32 at +0x{i:x}/+0x{j:x}")
            if i in lrel:
                require(lrel[i] == (exp_t, exp_k),
                        f"{fn_name}: Linux reloc {lrel[i]} != {(exp_t, exp_k)} at +0x{i:x}")
            else:
                is_call_jmp = i >= 1 and lb[i - 1] in (0xE8, 0xE9)
                is_rip_lea = i >= 2 and lb[i - 2] == 0x8D and (lb[i - 1] & 0xC7) == 0x05
                require(is_call_jmp or is_rip_lea,
                        f"{short_obj.os_name}-x86_64 {fn_name}+0x{i:x}: missing relocation and not CALL/JMP/LEA rel32")
                disp, = struct.unpack_from("<i", lb, i)
                dest = lstart + i + 4 + disp
                require(_target_matches_at(short_obj, dest, exp_t),
                        f"{short_obj.os_name}-x86_64 {fn_name}+0x{i:x}: inline ref goes to 0x{dest:x} {short_obj.func_by_offset.get(dest, [])}, expected {exp_t}")
                lb[i:i + 4] = b"\x00\x00\x00\x00"
                if i not in seen_lrel:
                    new_relocs.append((i, exp_t, "rel32"))
                    seen_lrel.add(i)
            for d in range(1, 4):
                off_map[i + d] = j + d
            i += 4
            j += 4
        elif lb[i] == 0xEB and rb[j] == 0xE9:
            require(i + 2 <= len(lb) and j + 5 <= len(rb), f"{fn_name}: truncated JMP relaxation at +0x{i:x}")
            disp8, = struct.unpack_from("<b", lb, i + 1)
            if (j + 1) in rrel:
                exp_t, exp_k = rrel[j + 1]
                require(exp_k == "rel32", f"{fn_name}: expected rel32 at +0x{j + 1:x}, got {exp_k!r}")
                dest = lstart + i + 2 + disp8
                require(_target_matches_at(short_obj, dest, exp_t),
                        f"{short_obj.os_name}-x86_64 {fn_name}+0x{i:x}: relaxed jmp rel8 goes to 0x{dest:x} {short_obj.func_by_offset.get(dest, [])}, expected {exp_t}")
            else:
                disp32, = struct.unpack_from("<i", rb, j + 1)
                branch_checks.append((i + 2 + disp8, j + 5 + disp32))
            i += 2
            j += 5
        elif 0x70 <= lb[i] <= 0x7F and j + 1 < len(rb) and rb[j] == 0x0F and rb[j + 1] == 0x80 + (lb[i] - 0x70):
            require(i + 2 <= len(lb) and j + 6 <= len(rb), f"{fn_name}: truncated Jcc relaxation at +0x{i:x}")
            disp8, = struct.unpack_from("<b", lb, i + 1)
            if (j + 2) in rrel:
                exp_t, exp_k = rrel[j + 2]
                require(exp_k == "rel32", f"{fn_name}: expected rel32 at +0x{j + 2:x}, got {exp_k!r}")
                dest = lstart + i + 2 + disp8
                require(_target_matches_at(short_obj, dest, exp_t),
                        f"{short_obj.os_name}-x86_64 {fn_name}+0x{i:x}: relaxed jcc rel8 goes to 0x{dest:x} {short_obj.func_by_offset.get(dest, [])}, expected {exp_t}")
            else:
                disp32, = struct.unpack_from("<i", rb, j + 2)
                branch_checks.append((i + 2 + disp8, j + 6 + disp32))
            i += 2
            j += 6
        elif (
            lb[i] == rb[j]
            and (lb[i] == 0xEB or 0x70 <= lb[i] <= 0x7F)
            and i + 1 < len(lb)
            and j + 1 < len(rb)
            and lb[i + 1] != rb[j + 1]
            and not (lb[i + 1] == 0xEB and rb[j + 1] == 0xE9)
        ):
            dl, = struct.unpack_from("<b", lb, i + 1)
            dr, = struct.unpack_from("<b", rb, j + 1)
            branch_checks.append((i + 2 + dl, j + 2 + dr))
            i += 2
            j += 2
        elif (
            lb[i] == 0xE9
            and rb[j] == 0xE9
            and (j + 1) not in rrel
            and i + 5 <= len(lb)
            and j + 5 <= len(rb)
            and lb[i + 1:i + 5] != rb[j + 1:j + 5]
        ):
            dl32, = struct.unpack_from("<i", lb, i + 1)
            dr32, = struct.unpack_from("<i", rb, j + 1)
            branch_checks.append((i + 5 + dl32, j + 5 + dr32))
            i += 5
            j += 5
        elif (
            lb[i] == 0x0F
            and rb[j] == 0x0F
            and i + 1 < len(lb)
            and j + 1 < len(rb)
            and 0x80 <= lb[i + 1] <= 0x8F
            and lb[i + 1] == rb[j + 1]
            and (j + 2) not in rrel
            and i + 6 <= len(lb)
            and j + 6 <= len(rb)
            and lb[i + 2:i + 6] != rb[j + 2:j + 6]
        ):
            dl32, = struct.unpack_from("<i", lb, i + 2)
            dr32, = struct.unpack_from("<i", rb, j + 2)
            branch_checks.append((i + 6 + dl32, j + 6 + dr32))
            i += 6
            j += 6
        elif lb[i] == rb[j]:
            i += 1
            j += 1
        else:
            raise ArtifactError(
                f"{fn_name}: cross-OS byte divergence at linux+0x{i:x} (0x{lb[i]:02x}) "
                f"vs ref+0x{j:x} (0x{rb[j]:02x})"
            )

    off_map[i] = j
    require(i == len(lb) and j == len(rb),
            f"{fn_name}: cross-OS relaxation length mismatch (ended at linux {i}/{len(lb)}, ref {j}/{len(rb)})")
    for lt, rt in branch_checks:
        require(off_map.get(lt) == rt,
                f"{fn_name}: internal branch target mismatch across relaxation (linux +0x{lt:x} -> {off_map.get(lt)}, ref +0x{rt:x})")

    new_relocs.sort()
    return NormalizedSlice(bytes(lb), new_relocs, len(lb))


def _matches_fork_alias(target, names):
    if target in names:
        return True
    m = re.match(r"^lantern_(?:%s)_(.+)$" % "|".join(FORKS), target)
    if m and f"lantern_{m.group(1)}" in names:
        return True
    return False


def _canonical_reloc_kind(isa, kind):
    if isa == "x86_64":
        if kind in ("PC32", "PLT32", "SIGNED", "BRANCH", "REL32"):
            return "rel32"
        return kind.lower()
    if isa == "arm64":
        if kind in ("CALL26", "BRANCH26"):
            return "call"
        if kind in ("ADR_PG_HI21", "PAGE21", "PAGEBASE_REL21"):
            return "adrp"
        if kind in ("ADD_LO12", "PAGEOFF12", "PAGEOFFSET_12A"):
            return "add_lo12"
        return kind.lower()
    return kind


def check_riscv_instruction_boundaries(raw_bytes):
    """Verify a RISC-V function slice tiles cleanly into 2-byte compressed and 4-byte instructions."""
    off = 0
    while off < len(raw_bytes):
        half, = struct.unpack_from("<H", raw_bytes, off)
        width = 4 if (half & 3) == 3 else 2
        require(width == 2 or (half & 0x1F) != 0x1F, f"unsupported RISC-V >32-bit instruction at 0x{off:x}")
        off += width
    require(off == len(raw_bytes), "RISC-V function does not end on an instruction boundary")


# ------------------------------------------------------------------ Object locating

def find_function_source(build_dir, isa, fn_name):
    """Detect `(source_kind, applicable_forks, applicable_oses)` from built objects."""
    oses = OSES[isa]
    linux_dir = build_dir / f"linux-{isa}" / "mainnet"
    common_p = linux_dir / "common.o"
    if common_p.is_file():
        common_obj = parse_object(common_p.read_bytes(), "linux", isa)
        if fn_name in common_obj.functions:
            return "common", [None], list(oses)
    app_p = linux_dir / "app.o"
    if app_p.is_file():
        app_obj = parse_object(app_p.read_bytes(), "linux", isa)
        if fn_name in app_obj.functions:
            return "app", [None], list(oses)
    forks_found = []
    for fk in FORKS:
        fp = linux_dir / f"{fk}.o"
        if fp.is_file():
            fobj = parse_object(fp.read_bytes(), "linux", isa)
            if fn_name in fobj.functions:
                forks_found.append(fk)
    if forks_found:
        return "fork", forks_found, list(oses)
    shell_oses = []
    for os_name in oses:
        sp = build_dir / f"{os_name}-{isa}" / "mainnet" / "shell.o"
        if sp.is_file():
            sobj = parse_object(sp.read_bytes(), os_name, isa)
            if fn_name in sobj.functions:
                shell_oses.append(os_name)
    if shell_oses:
        return "shell", [None], shell_oses
    entry_oses = []
    for os_name in oses:
        ep = build_dir / f"{os_name}-{isa}" / "entry.o"
        if ep.is_file():
            eobj = parse_object(ep.read_bytes(), os_name, isa)
            if fn_name in eobj.functions:
                entry_oses.append(os_name)
    if entry_oses:
        return "entry", [None], entry_oses
    raise ArtifactError(f"function {fn_name!r} not found in built {isa} objects under {build_dir}")


def object_path(build_dir, os_name, isa, preset, source, fork=None):
    if source == "common":
        return build_dir / f"{os_name}-{isa}" / preset / "common.o"
    if source == "app":
        return build_dir / f"{os_name}-{isa}" / preset / "app.o"
    if source == "fork":
        require(fork in FORKS, f"invalid fork {fork!r}")
        return build_dir / f"{os_name}-{isa}" / preset / f"{fork}.o"
    if source == "shell":
        return build_dir / f"{os_name}-{isa}" / preset / "shell.o"
    if source == "entry":
        return build_dir / f"{os_name}-{isa}" / "entry.o"
    raise ArtifactError(f"unknown source {source!r}")


# ------------------------------------------------------------------ Lean image generation & parsing

def lean_module_name(isa, fn_name):
    ns = reg_mod.NAMESPACE[isa]
    stem = "entry_start" if fn_name == "_start" else fn_name
    return f"LanternModels.{ns}.{stem}Image"


def lean_image_path(root, isa, fn_name):
    ns = reg_mod.NAMESPACE[isa]
    stem = "entry_start" if fn_name == "_start" else fn_name
    return root / "lean/Models/LanternModels" / ns / f"{stem}Image.lean"


def render_lean_image(isa, fn_name, source, variants):
    """Render `LanternModels.<NS>.<fn>Image.lean`.

    variants: list of `(os_opt, preset, fork_opt, NormalizedSlice)`
    """
    ns = reg_mod.NAMESPACE[isa]
    label = reg_mod.LABEL[isa]
    lean_ns = f"Lantern.Models.{ns}.{fn_name}"

    unique = []
    index_of = {}
    variant_rows = []
    for os_opt, preset, fork_opt, nslice in variants:
        key = (nslice.bytes, tuple(nslice.relocations))
        if key not in index_of:
            index_of[key] = len(unique)
            unique.append(nslice)
        variant_rows.append((os_opt, preset, fork_opt, index_of[key]))

    lines = [
        "import LanternModels.Image",
        "",
        "/-!",
        f"Built-code image for `{fn_name}` on {label} (`{source}` object).",
        f"Generated by `tests/runner/extract_fn_image.py --isa {isa} --fn {fn_name} --write`.",
        "-/",
        f"namespace {lean_ns}",
        "",
        "open Lantern.Models",
        "",
        f"def functionName : String := \"{fn_name}\"",
        f"def objectSource : String := \"{source}\"",
        "",
    ]

    for idx, nslice in enumerate(unique):
        lines.append(f"def bytes{idx} : ByteArray := ByteArray.mk #[")
        data = nslice.bytes
        for i in range(0, len(data), 16):
            row = ", ".join(f"0x{b:02x}" for b in data[i:i + 16])
            comma = "," if i + 16 < len(data) else ""
            lines.append(f"  {row}{comma}")
        lines.append("]")
        lines.append("")
        if isa == "arm64":
            require(len(data) % 4 == 0, f"{fn_name}: ARM64 byte length must be a multiple of 4")
            words = struct.unpack(f"<{len(data) // 4}I", data)
            lines.append(f"def words{idx} : Array (BitVec 32) := #[")
            for i in range(0, len(words), 4):
                row = ", ".join(f"0x{w:08x}#32" for w in words[i:i + 4])
                comma = "," if i + 4 < len(words) else ""
                lines.append(f"  {row}{comma}")
            lines.append("]")
            lines.append("")
        if nslice.relocations:
            lines.append(f"def relocations{idx} : List Relocation := [")
            for j, (off, tgt, kind) in enumerate(nslice.relocations):
                if isa == "riscv64":
                    validate_riscv_compressed_relocation(data, off, kind)
                kind = _image_reloc_spelling(isa, fn_name, kind)
                comma = "," if j + 1 < len(nslice.relocations) else ""
                lines.append(f"  ⟨0x{off:x}, \"{tgt}\", \"{kind}\"⟩{comma}")
            lines.append("]")
        else:
            lines.append(f"def relocations{idx} : List Relocation := []")
        lines.append("")

    if len(unique) == 1:
        lines.append("def bytes : ByteArray := bytes0")
        if isa == "arm64":
            lines.append("def words : Array (BitVec 32) := words0")
        lines.append("def relocations : List Relocation := relocations0")
        lines.append("")

    lines.extend([
        "structure Variant where",
        "  os : Option Os",
        "  preset : Preset",
        "  fork : Option Fork",
        "  imageIdx : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "def variants : List Variant := [",
    ])
    for j, (os_opt, preset, fork_opt, idx) in enumerate(variant_rows):
        os_s = f"some .{os_opt}" if os_opt else "none"
        fk_s = f"some .{fork_opt}" if fork_opt else "none"
        comma = "," if j + 1 < len(variant_rows) else ""
        lines.append(f"  ⟨{os_s}, .{preset}, {fk_s}, {idx}⟩{comma}")
    lines.append("]")
    lines.append("")
    lines.append("def codeImage (preset : Preset := .mainnet) (fork : Option Fork := none)")
    lines.append("    (bytesData : ByteArray := bytes0) (relocs : List Relocation := relocations0) : CodeImage :=")
    lines.append(f"  {{ isa := .{isa}")
    lines.append("    preset := preset")
    lines.append("    fork := fork")
    lines.append("    bytes := bytesData")
    lines.append(f"    functions := [{{ name := \"{fn_name}\", offset := 0, size := bytesData.size, forkDependent := {'true' if source == 'fork' else 'false'} }}]")
    lines.append("    relocations := relocs }")
    lines.append("")
    lines.append(f"end {lean_ns}")
    lines.append("")
    return "\n".join(lines)


def parse_lean_image(path, isa):
    """Parse a generated `<fn>Image.lean` into `(fn_name, source, images_by_idx, variants)`."""
    text = path.read_text(encoding="utf-8")
    m_fn = re.search(r'^def functionName : String := "([^"]+)"$', text, re.M)
    m_src = re.search(r'^def objectSource : String := "([^"]+)"$', text, re.M)
    require(m_fn and m_src, f"{path}: missing functionName or objectSource")
    fn_name, source = m_fn.group(1), m_src.group(1)

    bytes_map = {}
    for idx_s, body in re.findall(r'^def bytes(\d+) : ByteArray := ByteArray\.mk #\[([\s\S]*?)^\]', text, re.M):
        bytes_map[int(idx_s)] = bytes(int(h, 16) for h in re.findall(r'0x([0-9a-fA-F]{2})', body))

    if isa == "arm64":
        words_map = {}
        for idx_s, body in re.findall(r'^def words(\d+) : Array \(BitVec 32\) := #\[([\s\S]*?)^\]', text, re.M):
            words = [int(h, 16) for h in re.findall(r'0x([0-9a-fA-F]{8})#32', body)]
            words_map[int(idx_s)] = b"".join(w.to_bytes(4, "little") for w in words)
        for idx, b in bytes_map.items():
            require(words_map.get(idx) == b, f"{path}: words{idx} differs from bytes{idx}")

    relocs_map = {}
    for idx_s, body in re.findall(r'^def relocations(\d+) : List Relocation := \[([\s\S]*?)^\]', text, re.M):
        relocs_map[int(idx_s)] = [
            (int(off, 16), tgt, _image_reloc_spelling(isa, fn_name, kind))
            for off, tgt, kind in re.findall(r'⟨0x([0-9a-fA-F]+), "([^"]*)", "([^"]*)"⟩', body)
        ]

    require(bytes_map and bytes_map.keys() == relocs_map.keys(), f"{path}: mismatched bytes/relocations definitions")
    if isa == "riscv64":
        for idx, relocs in relocs_map.items():
            for off, _, kind in relocs:
                validate_riscv_compressed_relocation(bytes_map[idx], off, kind)

    m_var = re.search(r'^def variants : List Variant := \[([\s\S]*?)^\]', text, re.M)
    require(m_var, f"{path}: missing variants table")
    variants = []
    for os_s, preset_s, fk_s, idx_s in re.findall(
        r'⟨(none|some \.\w+), \.(\w+), (none|some \.\w+), (\d+)⟩', m_var.group(1)
    ):
        os_opt = None if os_s == "none" else os_s.split(".")[1]
        fk_opt = None if fk_s == "none" else fk_s.split(".")[1]
        idx = int(idx_s)
        require(idx in bytes_map, f"{path}: variant references missing imageIdx {idx}")
        variants.append((os_opt, preset_s, fk_opt, idx))
    require(variants, f"{path}: empty variants table")
    return fn_name, source, bytes_map, relocs_map, variants


# ------------------------------------------------------------------ Verification

def module_closure(root, modules):
    """Return set of transitive imported Lean module names from `modules`."""
    seen = set()
    todo = list(modules)
    bases = ("lean/Reference", "lean/Models", "lean/Proofs", "lean/Imports/ethlib", "tests/runner/lean", "build/bridge/crypto", "build/bridge/ethlib", "build/bridge/ssz")
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        rel = mod.replace(".", "/") + ".lean"
        for base in bases:
            p = root / base / rel
            if p.is_file():
                text = p.read_text(encoding="utf-8")
                todo.extend(re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.']+)", text))
                break
    return seen



# Unconditional RISC-V transfers can call or tail-call a function. Conditional
# C.BEQZ/C.BNEZ branches do not enter the external call registration check.
CALL_RELOC_KINDS = {
    "x86_64": {"rel32"},
    "arm64": {"call"},
    "riscv64": {"R_RISCV_CALL_PLT", "R_RISCV_JAL", "R_RISCV_RVC_JUMP"},
}


def _find_llvm_nm():
    found = shutil.which("llvm-nm")
    if found:
        return found
    cand = "/home/mihir/.cache/asm-lean/llvm-23.1.5/bin/llvm-nm"
    if Path(cand).is_file():
        return cand
    raise ArtifactError("llvm-nm not found in PATH")


def verify_external_callees(isa, build_dir=None, root=ROOT):
    """Verify pinned external dependency objects and exported symbols for `isa`."""
    build_dir = build_dir or (root / "build")
    reg = reg_mod.load(root)
    ext_callees = reg_mod.external_callees(reg, isa)
    out = {}
    for cname, ext in sorted(ext_callees.items()):
        relpath = ext["object_relpath"]
        exp_hashes = ext["object_sha256"]
        target_results = {}
        for target in reg_mod.TARGETS[isa]:
            os_name = target.split("-", 1)[0]
            obj_path = build_dir / target / relpath
            require(obj_path.is_file(), f"external callee {cname} ({target}): missing {obj_path}")
            raw = obj_path.read_bytes()
            actual_hash = hashlib.sha256(raw).hexdigest()
            require(
                actual_hash == exp_hashes[target],
                f"external callee {cname} ({target}): {relpath} sha256 {actual_hash} != {exp_hashes[target]}",
            )
            obj = parse_object(raw, os_name, isa)
            require(
                len(obj.text) > 0,
                f"external callee {cname} ({target}): empty .text in {relpath}",
            )
            nm_def = subprocess.run(
                [_find_llvm_nm(), "--defined-only", str(obj_path)],
                check=True, capture_output=True, text=True,
            ).stdout
            exp_sym = f"_{cname}" if os_name == "macos" else cname
            defined_syms = {
                line.split()[2]
                for line in nm_def.splitlines()
                if len(line.split()) == 3 and line.split()[1] in ("T", "t")
            }
            require(
                exp_sym in defined_syms,
                f"external callee {cname} ({target}): symbol {exp_sym} missing in {relpath}",
            )
            nm_undef = subprocess.run(
                [_find_llvm_nm(), "-u", str(obj_path)],
                check=True, capture_output=True, text=True,
            ).stdout.strip()
            require(
                not nm_undef,
                f"external callee {cname} ({target}): unexpected undefined symbols in {relpath}: {nm_undef}",
            )
            target_results[target] = actual_hash
        out[cname] = {"object": relpath, "targets": target_results}
    return out


def verify_isa_artifacts(isa, build_dir=None, only_fn=None, root=ROOT):
    """Verify all registered (or `only_fn`) proofs for `isa` against built objects & archives."""
    build_dir = build_dir or (root / "build")
    reg = reg_mod.load(root)
    ext_callees = reg_mod.external_callees(reg, isa)
    entries = dict(reg_mod.entries(reg, isa))
    oses = OSES[isa]
    targets = list(reg_mod.TARGETS[isa])
    ext_report = {}
    if ext_callees and any((build_dir / t / "deps").is_dir() for t in targets):
        ext_report = verify_external_callees(isa, build_dir=build_dir, root=root)

    if only_fn is not None:
        require(only_fn in entries, f"{only_fn}: not registered for {isa} in lean/verification-scope.json")
        selected = {only_fn: entries[only_fn]}
    else:
        selected = entries

    if not selected:
        return {
            "isa": isa,
            "functions": 0,
            "checked_targets": targets,
            "records": [],
        }

    # Cache parsed objects and archive members so checking many functions is fast.
    obj_cache = {}
    arch_cache = {}

    def get_obj(os_name, preset, source, fork):
        key = (os_name, preset, source, fork)
        if key not in obj_cache:
            p = object_path(build_dir, os_name, isa, preset, source, fork)
            require(p.is_file(), f"missing built object: {p}")
            raw = p.read_bytes()
            obj = parse_object(raw, os_name, isa)
            min_align = 2 if isa == "riscv64" else 16
            require(obj.text_align >= min_align, f"{p}: .text alignment {obj.text_align} < {min_align}")
            obj_cache[key] = (p, raw, obj)
        return obj_cache[key]

    def get_archive(os_name, preset, lx=False):
        key = (os_name, preset, lx)
        if key not in arch_cache:
            suffix = "-lx.a" if lx else ".a"
            p = build_dir / f"{os_name}-{isa}" / f"liblantern-{preset}{suffix}"
            require(p.is_file(), f"missing built archive: {p}")
            arch_cache[key] = parse_archive(p.read_bytes())
        return arch_cache[key]

    # Verify archive member equality once per (os, preset, object) encountered.
    checked_archive_objs = set()
    records = []
    target_ok = {t: True for t in targets}

    for fn_name, entry in selected.items():
        img_path = lean_image_path(root, isa, fn_name)
        require(img_path.is_file(), f"{fn_name}: missing Lean image {img_path.relative_to(root)}")
        expected_mod = lean_module_name(isa, fn_name)
        closure = module_closure(root, entry.get("modules", []))
        require(expected_mod in closure,
                f"{fn_name}: proof modules {entry.get('modules')} do not transitively import {expected_mod}")

        parsed_fn, source, bytes_map, relocs_map, variants = parse_lean_image(img_path, isa)
        require(parsed_fn == fn_name, f"{img_path}: functionName {parsed_fn!r} != {fn_name!r}")

        detected_src, detected_forks, detected_oses = find_function_source(build_dir, isa, fn_name)
        if source in ("common", "app", "fork"):
            # Allow `common` functions that also exist in `app`/`fork` to verify against their primary source.
            require(source == detected_src or (source in ("app", "fork") and fn_name in get_obj("linux", "mainnet", source, detected_forks[0])[2].functions),
                    f"{fn_name}: objectSource {source!r} invalid")
        else:
            require(source == detected_src, f"{fn_name}: objectSource {source!r} != {detected_src!r}")

        expected_forks = detected_forks if source == "fork" else [None]
        expected_oses = detected_oses if source in ("shell", "entry") else list(oses)

        var_map = {}
        for os_opt, preset, fk_opt, idx in variants:
            target_oses = expected_oses if os_opt is None else [os_opt]
            for os_n in target_oses:
                k = (os_n, preset, fk_opt)
                require(k not in var_map, f"{fn_name}: duplicate variant for {k}")
                var_map[k] = (bytes_map[idx], relocs_map[idx])

        per_pf_slices = {}
        for os_n in expected_oses:
            for preset in PRESETS:
                if source == "entry" and preset == "minimal":
                    # entry.o is a single file per target (independent of preset)
                    pass
                for fk in expected_forks:
                    k = (os_n, preset, fk)
                    if source == "entry" and k not in var_map and (os_n, "mainnet", None) in var_map:
                        k = (os_n, "mainnet", None)
                    require(k in var_map, f"{fn_name}: missing variant for {k}")
                    exp_bytes, exp_relocs = var_map[k]

                    p, raw_obj, obj = get_obj(os_n, preset, source, fk)
                    if source != "entry":
                        arch_key = (os_n, preset, source, fk)
                        if arch_key not in checked_archive_objs:
                            members = get_archive(os_n, preset, lx=False)
                            member_name = f"{fk}.o" if source == "fork" else f"{source}.o"
                            require(members.get(member_name) == raw_obj,
                                    f"{os_n}-{isa}/{preset}: liblantern-{preset}.a({member_name}) differs from {p.name}")
                            if isa != "riscv64" and source != "shell":
                                lx_members = get_archive(os_n, preset, lx=True)
                                require(member_name in lx_members,
                                        f"{os_n}-{isa}/{preset}: missing {member_name} in liblantern-{preset}-lx.a")
                            checked_archive_objs.add(arch_key)

                    nslice = normalize_slice(obj, fn_name, ref_reloc_offsets=exp_relocs, expected_len=len(exp_bytes))
                    if isa == "riscv64":
                        check_riscv_instruction_boundaries(nslice.bytes)
                    require(nslice.bytes == exp_bytes,
                            f"{fn_name} ({os_n}-{isa}, {preset}, {fk}): object bytes differ from {img_path.name}")
                    require(nslice.relocations == exp_relocs,
                            f"{fn_name} ({os_n}-{isa}, {preset}, {fk}): relocations differ from {img_path.name}")
                    fn_start = obj.functions[fn_name].offset
                    for rel_off, rel_tgt, rel_kind in nslice.relocations:
                        is_call_reloc = rel_kind in CALL_RELOC_KINDS.get(isa, set())
                        if is_call_reloc and isa == "x86_64":
                            is_call_reloc = rel_off >= 1 and obj.text[fn_start + rel_off - 1] in (0xE8, 0xE9)
                        if is_call_reloc:
                            is_internal = (
                                rel_tgt == fn_name
                                or rel_tgt.startswith(("lantern_", "lx_lantern_", ".local"))
                                or rel_tgt in {"_start", "main", "mainCRTStartup"}
                                or rel_tgt in obj.rodata_by_name
                                or rel_tgt in obj.functions
                            )
                            if not is_internal:
                                require(
                                    rel_tgt in ext_callees,
                                    f"{fn_name} ({os_n}-{isa}, {preset}, {fk}): unverified external call target {rel_tgt!r}",
                                )
                                target_key = f"{os_n}-{isa}"
                                ext_obj = build_dir / target_key / ext_callees[rel_tgt]["object_relpath"]
                                require(
                                    ext_obj.is_file() and rel_tgt in ext_report,
                                    f"{fn_name} ({target_key}): missing verified external object for {rel_tgt!r}",
                                )
                    per_pf_slices.setdefault((preset, fk), {})[os_n] = (obj, nslice)

        if isa == "x86_64" and source in ("common", "app", "fork"):
            for (preset, fk), os_map in per_pf_slices.items():
                unique_slices = {(ns.bytes, tuple(ns.relocations)) for _, ns in os_map.values()}
                if len(unique_slices) > 1:
                    require("linux" in os_map,
                            f"{fn_name} ({preset}, {fk}): non-Linux OS images differ without Linux reference")
                    non_linux = [ns for o, (_, ns) in os_map.items() if o != "linux"]
                    require(len({(ns.bytes, tuple(ns.relocations)) for ns in non_linux}) == 1,
                            f"{fn_name} ({preset}, {fk}): Windows and macOS images differ")
                    linux_obj, linux_ns = os_map["linux"]
                    checked_linux = verify_x86_64_relaxation(linux_obj, fn_name, linux_ns, non_linux[0])
                    require(checked_linux.bytes == linux_ns.bytes and checked_linux.relocations == linux_ns.relocations,
                            f"{fn_name} ({preset}, {fk}): Linux relaxation normalization mismatch")

        record = {
            "function": fn_name,
            "source": source,
            "image_module": expected_mod,
            "variants_checked": len(expected_oses) * len(PRESETS) * len(expected_forks),
            "unique_images": len(bytes_map),
            "image_sha256": hashlib.sha256(img_path.read_bytes()).hexdigest(),
        }
        if fn_name == "lantern_app_store_slot":
            from check_app_store_slot_linked import check_target as check_app_store_slot

            for target in targets:
                linked = check_app_store_slot(build_dir / target, target, _find_llvm_nm())
                record.setdefault("linked_bodies", {})[target] = sum(len(r["bindings"]) for r in linked)
        if fn_name == "lantern_node_store_slot":
            from check_node_store_slot_linked import check_target as check_node_store_slot

            for target in targets:
                linked = check_node_store_slot(build_dir / target, target)
                record.setdefault("linked_calls", {})[target] = sum(
                    len(profile["calls"]) for row in linked for profile in row["bindings"]
                )
        if fn_name == "lantern_metrics_observe":
            from check_metrics_observe_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target)
                record.setdefault("linked_bodies", {})[target] = sum(len(r["bindings"]) for r in linked)
        if fn_name == "lantern_api_pending_kind":
            from check_api_pending_kind_linked import check_target

            for target in targets:
                linked, _ = check_target(build_dir / target, target, _find_llvm_nm())
                record.setdefault("linked_bodies", {})[target] = sum(len(r["bindings"]) for r in linked)
        if fn_name in ("lantern_node_side_end", "lantern_node_seg_end"):
            from check_node_segment_end_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_db_append":
            from check_node_db_append_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_append_pending_deposit":
            from check_append_pending_deposit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_node_max_blobs", "lantern_node_max_blocks"):
            from check_node_fork_limit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_node_op_fork", "lantern_app_hex_digit"):
            from check_word_helpers_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_node_find_peer", "lantern_node_find_message", "lantern_node_find_stream",
                       "lantern_node_find_opening", "lantern_node_stream_list", "lantern_node_free_responses"):
            from check_node_find_handle_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_column_count":
            from check_node_column_count_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_should_build_on_full":
            from check_should_build_on_full_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_should_extend_payload":
            from check_should_extend_payload_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_is_bid_compatible_with_head":
            from check_is_bid_compatible_with_head_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_validate_merge_block":
            from check_validate_merge_block_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_sync_values":
            from check_node_sync_values_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_p2p_append":
            from check_node_p2p_append_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_dv_datagram":
            from check_app_dv_datagram_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_committee_key":
            from check_committee_key_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sig_find":
            from check_sig_find_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sig_find_indexed":
            from check_sig_find_indexed_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_builder_fail":
            from check_app_builder_fail_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_identity_put":
            from check_app_identity_put_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_free_envelope":
            from check_node_free_envelope_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_free_block":
            from check_node_free_block_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_attnets_set":
            from check_node_attnets_set_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_gossip_state_done":
            from check_node_gossip_state_done_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_pool_check_done":
            from check_node_pool_check_done_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_pool_drop":
            from check_node_pool_drop_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_envelope_drop":
            from check_node_envelope_drop_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_envelope_import_event":
            from check_node_envelope_import_event_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_produce_fail_at":
            from check_node_produce_fail_at_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_envelope_import":
            from check_node_envelope_import_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_drop_peer":
            from check_node_drop_peer_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_api_due":
            from check_app_api_due_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_api_note":
            from check_app_api_note_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_vote_counts":
            from check_node_vote_counts_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_met_delay":
            from check_app_met_delay_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_api_room":
            from check_app_api_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_met_room":
            from check_app_met_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_met_close":
            from check_app_met_close_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_api_close":
            from check_app_api_close_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_db_envelope_put":
            from check_node_db_envelope_put_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_children":
            from check_node_children_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_early":
            from check_node_early_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_vote_due":
            from check_node_vote_due_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_serve_slot":
            from check_node_serve_slot_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_serve":
            from check_node_serve_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_await":
            from check_node_await_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_justified":
            from check_node_justified_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_ptc_event":
            from check_node_ptc_event_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_archive_done":
            from check_node_archive_done_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_reorg_count":
            from check_node_reorg_count_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_eth1_check_due":
            from check_node_eth1_check_due_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_archive_queue":
            from check_node_archive_queue_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_custody_due":
            from check_node_custody_due_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_p2p_notices":
            from check_node_p2p_notices_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_subnet_topics":
            from check_node_subnet_topics_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_votes":
            from check_node_votes_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_envelope_event":
            from check_node_envelope_event_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_envelope_response":
            from check_node_envelope_response_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_envelope_gossip":
            from check_node_envelope_gossip_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_gossip_shed":
            from check_node_gossip_shed_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_sync_gap":
            from check_node_sync_gap_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_short_columns":
            from check_node_short_columns_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_status_refresh":
            from check_node_status_refresh_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_column_raise_topics":
            from check_node_column_raise_topics_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_gossip_state":
            from check_node_gossip_state_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_health":
            from check_produce_health_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_key_sum_scan":
            from check_key_sum_scan_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_db_fit":
            from check_app_db_fit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_db_history":
            from check_app_db_history_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_buf_grow":
            from check_app_buf_grow_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_buf_drop":
            from check_app_buf_drop_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_base64url":
            from check_app_line_base64url_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_base64url":
            from check_app_base64url_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_type_of_kind":
            from check_node_type_of_kind_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_categories":
            from check_app_categories_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_body_item":
            from check_node_body_item_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_choice":
            from check_produce_choice_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_upgrade_header":
            from check_upgrade_header_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_layout":
            from check_node_layout_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_takes_slashing":
            from check_produce_takes_slashing_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sort_u64":
            from check_sort_u64_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sort_by_eligibility":
            from check_sort_by_eligibility_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_store_justified_checkpoint_state":
            from check_store_justified_checkpoint_state_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_slashed":
            from check_produce_slashed_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_state_cache_init":
            from check_state_cache_init_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_met_obs":
            from check_app_met_obs_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_state_cache_size":
            from check_state_cache_size_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sr_layout":
            from check_sr_layout_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_init":
            from check_seen_init_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_db_init":
            from check_db_init_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_effective_balance_updates":
            from check_process_effective_balance_updates_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_is_valid_switch_to_compounding_request":
            from check_is_valid_switch_to_compounding_request_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_matching_head_attestations":
            from check_get_matching_head_attestations_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_matching_target_attestations":
            from check_get_matching_target_attestations_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_matching_source_attestations":
            from check_get_matching_source_attestations_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_eligible_validator_indices":
            from check_get_eligible_validator_indices_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_apply_withdrawals":
            from check_apply_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_eth1_data":
            from check_process_eth1_data_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_switch_to_compounding_validator":
            from check_switch_to_compounding_validator_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_queue_excess_active_balance":
            from check_queue_excess_active_balance_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_settle_builder_payment":
            from check_settle_builder_payment_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_set_or_append_list":
            from check_set_or_append_list_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_beacon_state_copy_size":
            from check_beacon_state_copy_size_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_slots_room":
            from check_slots_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_block_room":
            from check_block_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), all_binaries=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_upgrade_size":
            from check_upgrade_size_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_beacon_state_copy":
            from check_beacon_state_copy_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sr_hash":
            from check_sr_hash_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_compute_fork_data_root":
            from check_sr_hash_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), fork_data=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_compute_domain":
            from check_sr_hash_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), domain=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_domain":
            from check_sr_hash_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), get_domain=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_is_valid_merkle_branch":
            from check_sr_hash_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), merkle=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_merkle_root":
            from check_sr_hash_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), merkle_root=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_compute_shuffled_index":
            from check_shuffled_index_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_compute_shuffled_permutation":
            from check_shuffled_permutation_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_compute_committee":
            from check_compute_committee_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_compute_exit_epoch_and_update_churn":
            from check_exit_churn_update_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_compute_consolidation_epoch_and_update_churn":
            from check_consolidation_churn_update_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_on_tick":
            from check_on_tick_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_upgrade_bid":
            from check_upgrade_bid_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_add_builder_to_registry":
            from check_add_builder_to_registry_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_builder_withdrawals":
            from check_get_builder_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_builders_sweep_withdrawals":
            from check_get_builders_sweep_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_validators_sweep_withdrawals":
            from check_get_validators_sweep_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_pending_partial_withdrawals":
            from check_get_pending_partial_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_unslashed_participating_indices":
            from check_get_unslashed_participating_indices_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_inactivity_updates":
            from check_process_inactivity_updates_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_pending_consolidations":
            from check_process_pending_consolidations_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_builder_pending_payments":
            from check_process_builder_pending_payments_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_builder_exit_request":
            from check_process_builder_exit_request_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_add_validator_to_registry":
            from check_add_validator_to_registry_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_committee_count_per_slot":
            from check_get_committee_count_per_slot_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), all_binaries=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_weigh_justification_and_finalization":
            from check_weigh_justification_and_finalization_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_slashings":
            from check_process_slashings_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sr_zeros":
            from check_sr_zeros_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_merkle_zeros":
            from check_merkle_zeros_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_validator_from_deposit":
            from check_get_validator_from_deposit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_deposit_request":
            from check_process_deposit_request_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_update_payload_expected_withdrawals":
            from check_update_payload_expected_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_participation_record_updates":
            from check_process_participation_record_updates_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sr_levels_used":
            from check_sr_levels_used_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_participation_flag_updates":
            from check_process_participation_flag_updates_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_ptc":
            from check_get_ptc_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_indexed_payload_attestation":
            from check_get_indexed_payload_attestation_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_is_execution_enabled":
            from check_is_execution_enabled_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_is_merge_transition_block":
            from check_is_merge_transition_block_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_is_attestation_same_slot":
            from check_is_attestation_same_slot_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_viable_leaf":
            from check_viable_leaf_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_store_payload_status":
            from check_store_payload_status_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_peer_serves":
            from check_node_peer_serves_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_e1_abi_check":
            from check_e1_abi_check_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_e1_qty":
            from check_e1_qty_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_e1_hex":
            from check_e1_hex_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_rlp_uint256":
            from check_rlp_uint256_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_rlp_uint":
            from check_rlp_uint_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_trie_key":
            from check_trie_key_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_trie_hp":
            from check_trie_hp_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_update_pending_partial_withdrawals":
            from check_update_pending_partial_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_update_builder_pending_withdrawals":
            from check_update_builder_pending_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_payload_parent":
            from check_node_payload_parent_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_proposer_lookahead":
            from check_node_proposer_lookahead_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_state_checkpoints":
            from check_node_state_checkpoints_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_randao_mixes_reset":
            from check_process_randao_mixes_reset_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_eth1_data_reset":
            from check_process_eth1_data_reset_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_process_slashings_reset":
            from check_process_slashings_reset_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_in_slashing":
            from check_produce_in_slashing_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_ancestor":
            from check_ancestor_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_next_fork_epoch":
            from check_next_fork_epoch_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_custody":
            from check_node_custody_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_db_find":
            from check_db_find_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_db_find_root":
            from check_db_find_root_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_add_block":
            from check_seen_add_block_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_next_peer":
            from check_node_next_peer_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_node_serving", "lantern_node_entry_serving"):
            from check_node_serving_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_blobs_held":
            from check_node_blobs_held_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_eth1_period":
            from check_node_eth1_period_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_window":
            from check_node_window_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_concat_withdrawals":
            from check_concat_withdrawals_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_db_drop_sidecars":
            from check_db_drop_sidecars_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sr_clean":
            from check_sr_clean_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_reward_entry":
            from check_node_reward_entry_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_upgrade_empty_header":
            from check_upgrade_empty_header_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_differ":
            from check_produce_differ_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_copy_bits":
            from check_produce_copy_bits_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_att_bits":
            from check_produce_att_bits_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_upgrade_deposit_count":
            from check_upgrade_deposit_count_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_committee_find":
            from check_committee_find_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_payload_vote":
            from check_payload_vote_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_block_scratch":
            from check_block_scratch_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_bid_parts":
            from check_produce_bid_parts_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_validator_room":
            from check_validator_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_requests_room":
            from check_requests_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_parent_room":
            from check_parent_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_ptc_at":
            from check_ptc_at_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_protocol":
            from check_node_protocol_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_rlp_head", "lantern_rlp_prefix"):
            from check_rlp_header_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_aggregate":
            from check_node_aggregate_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_eth1_snapshot_size":
            from check_node_eth1_snapshot_size_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_floors":
            from check_seen_floors_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_known":
            from check_seen_known_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_block_lookup":
            from check_block_lookup_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_gossip_held":
            from check_node_gossip_held_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_sidecar_time":
            from check_sidecar_time_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_checkpoint_is":
            from check_checkpoint_is_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_checkpoint_block":
            from check_get_checkpoint_block_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_finalized_is_ancestor":
            from check_finalized_is_ancestor_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_add_deltas":
            from check_add_deltas_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_p2p_left":
            from check_node_p2p_left_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_new_checkpoint":
            from check_node_new_checkpoint_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_db_insert":
            from check_db_insert_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_add_root":
            from check_seen_add_root_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_append_withdrawal", "lantern_append_address_withdrawal"):
            from check_withdrawal_append_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), name=fn_name)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_space":
            from check_app_space_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_verify_attestation_payload_status":
            from check_verify_attestation_payload_status_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_enr_pair":
            from check_node_enr_pair_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_peer_room":
            from check_node_peer_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_committee_fraction":
            from check_committee_fraction_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_boost_applies":
            from check_boost_applies_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), all_binaries=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_attestation_score":
            from check_attestation_score_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), all_binaries=True)
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in {"lantern_app_decimal", "lantern_app_number"}:
            from check_app_decimal_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in {"lantern_app_ipv4", "lantern_app_dotted"}:
            from check_app_ipv4_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_e1v_match":
            from check_e1v_match_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_db_word":
            from check_db_word_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_db_differ":
            from check_db_differ_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_db_envelope":
            from check_node_db_envelope_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_blob_held":
            from check_node_blob_held_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_columns_held":
            from check_node_columns_held_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_record_room":
            from check_record_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_find_node":
            from check_find_node_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_find_header":
            from check_seen_find_header_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_engine_consume":
            from check_node_engine_consume_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_out_consume":
            from check_node_out_consume_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_eth1_block_drop":
            from check_node_eth1_block_drop_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_out_count":
            from check_node_out_count_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_name_is":
            from check_app_name_is_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_recon_count":
            from check_node_recon_count_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_find_root":
            from check_seen_find_root_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_find_pubkey", "lantern_builder_find"):
            from check_pubkey_lookup_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_seen_find_block", "lantern_node_pow_block"):
            from check_root_lookup_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_e1v_same", "lantern_produce_same_data"):
            from check_consensus_equality_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_produce_room":
            from check_produce_room_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_e1_close":
            from check_e1_close_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_upgrade_builder_count":
            from check_upgrade_builder_count_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_verify_execution_requests_limits", "lantern_verify_block_body_operation_limits"):
            from check_gossip_limits_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_node_max_columns", "lantern_node_max_payloads"):
            from check_node_request_limit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]
                            if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_eth1_reach":
            from check_node_eth1_reach_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_app_builder_handle", "lantern_app_engine_handle"):
            from check_app_handle_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), function=fn_name)
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name in ("lantern_app_met_slot", "lantern_app_api_slot", "lantern_app_buf_find", "lantern_app_work_entry"):
            from check_app_connection_slot_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm(), function=fn_name)
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_path":
            from check_app_line_path_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_to":
            from check_app_line_to_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_subnets_want":
            from check_node_subnets_want_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_syncnets_want":
            from check_node_syncnets_want_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_el_hash":
            from check_node_el_hash_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_payload_retry":
            from check_node_payload_retry_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_new_block":
            from check_node_new_block_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_hex":
            from check_app_line_hex_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_digits":
            from check_app_digits_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_u64":
            from check_app_line_u64_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_ip4":
            from check_app_line_ip4_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_arg_path":
            from check_app_arg_path_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_dv_put":
            from check_app_dv_put_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_path":
            from check_app_path_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_db_file":
            from check_app_db_file_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_balance_churn_limit":
            from check_get_balance_churn_limit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_exit_churn_limit":
            from check_get_exit_churn_limit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_consolidation_churn_limit":
            from check_get_consolidation_churn_limit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_base_reward_per_increment":
            from check_get_base_reward_per_increment_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_verify_data_column_sidecar":
            from check_verify_data_column_sidecar_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_base_reward":
            from check_get_base_reward_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_proposer_reward":
            from check_get_proposer_reward_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_activation_exit_churn_limit":
            from check_get_activation_exit_churn_limit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_activation_churn_limit":
            from check_get_activation_churn_limit_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_builder_payment_quorum_threshold":
            from check_get_builder_payment_quorum_threshold_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_get_ancestor":
            from check_get_ancestor_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_checkpoint_block":
            from check_checkpoint_block_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_ptc_vote":
            from check_ptc_vote_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_find_key":
            from check_seen_key_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"] if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_add_key":
            from check_seen_key_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"] if binding["name"] == fn_name]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_index":
            from check_seen_index_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_superset":
            from check_seen_superset_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_seen_add_bits":
            from check_seen_add_bits_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_text":
            from check_app_line_text_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_start":
            from check_app_line_start_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_db_record":
            from check_app_db_record_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_line_clear":
            from check_app_line_clear_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_app_fork":
            from check_app_fork_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_node_fork":
            from check_node_fork_linked import check_target

            for target in targets:
                linked = check_target(build_dir / target, target, _find_llvm_nm())
                bindings = [binding for row in linked for binding in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(binding["calls"]) for binding in bindings)
        if fn_name == "lantern_store_size":
            from check_store_size_linked import check_target as check_store_size

            for target in targets:
                linked = list(check_store_size(build_dir / target, target, _find_llvm_nm()))
                bindings = [item for row in linked for item in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(item["callers"]) for item in bindings)
        if fn_name == "lantern_store_copy":
            from check_store_copy_linked import check_target as check_store_copy

            for target in targets:
                linked = list(check_store_copy(build_dir / target, target, _find_llvm_nm()))
                bindings = [item for row in linked for item in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(item["callers"]) for item in bindings)
        if fn_name == "lantern_store_prune":
            from check_store_prune_linked import check_target as check_store_prune

            for target in targets:
                linked = list(check_store_prune(build_dir / target, target, _find_llvm_nm()))
                bindings = [item for row in linked for item in row["bindings"]]
                record.setdefault("linked_bodies", {})[target] = len(bindings)
                record.setdefault("linked_calls", {})[target] = sum(len(item["callers"]) for item in bindings)
        if fn_name == "lantern_seen_bits_room":
            from check_seen_bits_room_linked import check_target as check_seen_bits_room

            for target in targets:
                linked = list(check_seen_bits_room(build_dir / target, target, _find_llvm_nm()))
                record.setdefault("linked_bodies", {})[target] = sum(len(row["entries"]) for row in linked)
                record.setdefault("linked_calls", {})[target] = sum(len(row["calls"]) for row in linked)
        if fn_name == "lantern_seen_root_room":
            from check_seen_root_room_linked import check_target as check_seen_root_room

            for target in targets:
                linked = list(check_seen_root_room(build_dir / target, target, _find_llvm_nm()))
                record.setdefault("linked_bodies", {})[target] = sum(len(row["entries"]) for row in linked)
                record.setdefault("linked_calls", {})[target] = sum(len(row["calls"]) for row in linked)
        if fn_name == "lantern_seen_key_room":
            from check_seen_key_room_linked import check_target as check_seen_key_room

            for target in targets:
                linked = list(check_seen_key_room(build_dir / target, target, _find_llvm_nm()))
                record.setdefault("linked_bodies", {})[target] = sum(len(row["entries"]) for row in linked)
                record.setdefault("linked_calls", {})[target] = sum(len(row["calls"]) for row in linked)
        if fn_name == "lantern_finalized_slot":
            from check_finalized_slot_linked import check_target as check_finalized_slot

            for target in targets:
                linked = list(check_finalized_slot(build_dir / target, target, _find_llvm_nm()))
                record.setdefault("linked_bodies", {})[target] = sum(len(row["entries"]) for row in linked)
                record.setdefault("linked_calls", {})[target] = sum(len(row["calls"]) for row in linked)
        if fn_name == "lantern_db_layout":
            from check_db_layout_linked import check_target

            for target in targets:
                linked = list(check_target(build_dir, target))
                record.setdefault("linked_bodies", {})[target] = sum(len(r["bindings"]) for r in linked)
        records.append(record)

    return {
        "isa": isa,
        "functions": len(records),
        "checked_targets": [t for t in targets if target_ok[t]],
        "external_callees": ext_report,
        "records": records,
    }
