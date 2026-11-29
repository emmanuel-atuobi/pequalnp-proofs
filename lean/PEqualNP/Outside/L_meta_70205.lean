import PEqualNP.Defs

namespace PEqualNP.Outside.AO2_Lmeta70205

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [
  ⟨GateOp.or, [2, 3]⟩,
  ⟨GateOp.or, [1, 10]⟩,
  ⟨GateOp.or, [0, 11]⟩,
  ⟨GateOp.or, [5, 6]⟩,
  ⟨GateOp.or, [8, 13]⟩,
  ⟨GateOp.and, [12, 7]⟩,
  ⟨GateOp.and, [4, 14]⟩,
  ⟨GateOp.and, [11, 5]⟩,
  ⟨GateOp.and, [10, 6]⟩,
  ⟨GateOp.or, [15, 16]⟩,
  ⟨GateOp.or, [19, 17]⟩,
  ⟨GateOp.or, [20, 18]⟩
    ],
    output := 21 }

lemma wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma wit_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.AO2_Lmeta70205

theorem PEqualNP.Outside.L_meta_70205 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771044 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.AO2_Lmeta70205.wit, PEqualNP.Outside.AO2_Lmeta70205.wit_basis, PEqualNP.Outside.AO2_Lmeta70205.wit_rb, by decide, by decide +kernel⟩
