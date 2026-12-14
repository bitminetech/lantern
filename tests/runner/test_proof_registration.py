#!/usr/bin/env python3
"""Registration schema tests. Run with python3 -I tests/runner/test_proof_registration.py."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate_proof_files as generated
import proof_registration as registration

LEAF = "lantern_get_pending_balance_to_withdraw_for_builder"
OTHER = "lantern_can_builder_cover_bid"
ABI = "Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI"


class ProofRegistrationTests(unittest.TestCase):
    def setUp(self):
        self.scope = registration.load()

    def test_abi_equal_spelling_is_scoped_to_leaf_and_exact_contract(self):
        leaf = self.scope["functions"][LEAF]
        for isa, namespace in registration.NAMESPACE.items():
            prefix = f"Lantern.{namespace}.{LEAF}"
            canonical = f"{prefix}.equal"
            valid = f"{prefix}.ABI.equal"
            other_isa = "ARM64" if isa == "x86_64" else "X86_64"
            with self.subTest(isa=isa):
                self.assertEqual(registration.theorem_names(LEAF, isa, ABI), [canonical, valid])
                self.assertEqual(registration.theorem_names(LEAF, isa, ABI.removesuffix(".ABI")), [canonical])
                self.assertEqual(registration.theorem_names(OTHER, isa, ABI), [f"Lantern.{namespace}.{OTHER}.equal"])
            for rejected in (
                f"Lantern.{other_isa}.{LEAF}.ABI.equal",
                f"Lantern.{namespace}.{OTHER}.ABI.equal",
                f"{prefix}.Custom.equal",
                f"Unreviewed.{namespace}.{LEAF}.ABI.equal",
            ):
                with self.subTest(isa=isa, theorem=rejected):
                    original = leaf[isa]["theorem"]
                    leaf[isa]["theorem"] = rejected
                    self.assertTrue(any(f"{LEAF} on {isa}: theorem must be " in failure
                                        for failure in registration.problems(self.scope)))
                    leaf[isa]["theorem"] = original

    def test_control_trace_requires_its_exact_theorem_and_a_core_registration(self):
        for isa, namespace in registration.NAMESPACE.items():
            prefix = f"Lantern.{namespace}.{LEAF}.ABI"
            registered = self.scope["functions"][LEAF][isa]
            self.assertIsNone(registration.control_trace_problem(LEAF, isa, ABI, registered))
            for rejected in (None, False, "", "False", f"{prefix}.publicTrace", f"{prefix}.wrongControlTrace"):
                with self.subTest(isa=isa, theorem=rejected):
                    invalid = dict(registered, control_trace=rejected)
                    self.assertEqual(registration.control_trace_problem(LEAF, isa, ABI, invalid),
                                     f"control_trace must be {prefix}.controlTrace")
            self.assertEqual(registration.control_trace_problem(LEAF, isa, ABI, dict(registered, kind="target")),
                             "control_trace requires a core equal registration")

    def test_audit_retains_both_mandatory_theorems(self):
        entry = self.scope["functions"][LEAF]["x86_64"]
        self.assertEqual(generated.entry_theorems(entry),
                         [entry[key] for key in ("theorem", "public_trace", "non_vacuity", "control_trace")])
        for key in ("theorem", "public_trace"):
            with self.subTest(missing=key):
                malformed = {field: value for field, value in entry.items() if field != key}
                with self.assertRaises(KeyError):
                    generated.entry_theorems(malformed)

    def test_statement_expects_closed_instruction_runs(self):
        signatures = {
            "x86_64": ("Lantern.Models.X86_64.Run e.fetch e.cpu trace f",
                       "Lantern.Proofs.X86_64.Contract.closes 0 trace = true", "trace.map Prod.fst"),
            "arm64": ("Lantern.Proofs.ARM64.Contract.DWalk e.prog e.mkEvent 0 e.state f trace",
                      "trace.map Lantern.Proofs.ARM64.Contract.Event.pc"),
            "riscv64": ("e.execRun e.sail e.cpu f.sail f.cpu trace",
                        "trace.map Lantern.Proofs.RISCV64.Contract.Event.pc"),
        }
        for isa, fragments in signatures.items():
            with self.subTest(isa=isa):
                result = generated.statement_file(self.scope, LEAF, isa)
                for fragment in fragments:
                    self.assertIn(fragment, result)
                self.assertIn("controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂", result)
                self.assertEqual(result.count(self.scope["functions"][LEAF][isa]["control_trace"]), 1)


if __name__ == "__main__":
    unittest.main()
