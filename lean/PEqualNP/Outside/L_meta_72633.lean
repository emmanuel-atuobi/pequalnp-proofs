import PEqualNP.Defs

namespace PEqualNP.Outside.AO2_Lmeta72633

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [
  ⟨GateOp.or, [3, 4]⟩,
  ⟨GateOp.or, [1, 10]⟩,
  ⟨GateOp.or, [2, 11]⟩,
  ⟨GateOp.or, [5, 6]⟩,
  ⟨GateOp.or, [7, 13]⟩,
  ⟨GateOp.or, [8, 14]⟩,
  ⟨GateOp.and, [0, 15]⟩,
  ⟨GateOp.and, [12, 9]⟩,
  ⟨GateOp.and, [10, 5]⟩,
  ⟨GateOp.and, [4, 6]⟩,
  ⟨GateOp.or, [16, 17]⟩,
  ⟨GateOp.or, [20, 18]⟩,
  ⟨GateOp.or, [21, 19]⟩
    ],
    output := 22 }

lemma wit_basis : PEqualNP.MetaComplexity.Monotone2 wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma wit_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.AO2_Lmeta72633

theorem PEqualNP.Outside.L_meta_72633 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20496911 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.AO2_Lmeta72633.wit, PEqualNP.Outside.AO2_Lmeta72633.wit_basis, PEqualNP.Outside.AO2_Lmeta72633.wit_rb, by decide, by decide +kernel⟩
