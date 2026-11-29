import PEqualNP.Defs

namespace PEqualNP.Outside.AO2_Lmeta70898

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [
  ⟨GateOp.or, [0, 4]⟩,
  ⟨GateOp.or, [3, 12]⟩,
  ⟨GateOp.or, [5, 13]⟩,
  ⟨GateOp.or, [0, 2]⟩,
  ⟨GateOp.or, [5, 15]⟩,
  ⟨GateOp.and, [0, 7]⟩,
  ⟨GateOp.and, [1, 8]⟩,
  ⟨GateOp.and, [16, 6]⟩,
  ⟨GateOp.and, [14, 9]⟩,
  ⟨GateOp.and, [12, 10]⟩,
  ⟨GateOp.or, [11, 17]⟩,
  ⟨GateOp.or, [22, 18]⟩,
  ⟨GateOp.or, [23, 19]⟩,
  ⟨GateOp.or, [24, 20]⟩,
  ⟨GateOp.or, [25, 21]⟩
    ],
    output := 26 }

lemma wit_basis : PEqualNP.MetaComplexity.Monotone2 wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma wit_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.AO2_Lmeta70898

theorem PEqualNP.Outside.L_meta_70898 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44973562171 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.AO2_Lmeta70898.wit, PEqualNP.Outside.AO2_Lmeta70898.wit_basis, PEqualNP.Outside.AO2_Lmeta70898.wit_rb, by decide, by decide +kernel⟩
