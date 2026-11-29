import PEqualNP.Defs

namespace PEqualNP.Outside.AO2_Lmeta74139

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [
  ⟨GateOp.or, [1, 2]⟩,
  ⟨GateOp.or, [0, 2]⟩,
  ⟨GateOp.or, [3, 11]⟩,
  ⟨GateOp.or, [5, 8]⟩,
  ⟨GateOp.or, [9, 13]⟩,
  ⟨GateOp.or, [6, 7]⟩,
  ⟨GateOp.or, [5, 15]⟩,
  ⟨GateOp.or, [9, 16]⟩,
  ⟨GateOp.or, [8, 15]⟩,
  ⟨GateOp.and, [12, 16]⟩,
  ⟨GateOp.and, [10, 18]⟩,
  ⟨GateOp.and, [3, 17]⟩,
  ⟨GateOp.and, [4, 14]⟩,
  ⟨GateOp.or, [19, 20]⟩,
  ⟨GateOp.or, [23, 21]⟩,
  ⟨GateOp.or, [24, 22]⟩
    ],
    output := 25 }

lemma wit_basis : PEqualNP.MetaComplexity.Monotone2 wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma wit_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.AO2_Lmeta74139

theorem PEqualNP.Outside.L_meta_74139 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983879 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.AO2_Lmeta74139.wit, PEqualNP.Outside.AO2_Lmeta74139.wit_basis, PEqualNP.Outside.AO2_Lmeta74139.wit_rb, by decide, by decide +kernel⟩
