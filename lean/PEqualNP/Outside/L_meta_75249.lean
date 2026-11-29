import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75249

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [
  ⟨GateOp.or, [2, 3]⟩,
  ⟨GateOp.or, [1, 10]⟩,
  ⟨GateOp.or, [6, 9]⟩,
  ⟨GateOp.or, [6, 7]⟩,
  ⟨GateOp.or, [8, 13]⟩,
  ⟨GateOp.and, [0, 14]⟩,
  ⟨GateOp.and, [11, 9]⟩,
  ⟨GateOp.and, [10, 12]⟩,
  ⟨GateOp.or, [4, 5]⟩,
  ⟨GateOp.or, [18, 15]⟩,
  ⟨GateOp.or, [19, 16]⟩,
  ⟨GateOp.or, [20, 17]⟩
    ],
    output := 21 }

lemma wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma wit_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_75249

theorem PEqualNP.Outside.L_meta_75249 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148463 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_75249.wit, PEqualNP.Outside.L_meta_75249.wit_basis, PEqualNP.Outside.L_meta_75249.wit_rb, by decide, by decide +kernel⟩
