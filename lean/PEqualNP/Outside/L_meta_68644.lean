import PEqualNP.Defs

namespace PEqualNP.Outside.AO2_Lmeta68644

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [
  ⟨GateOp.or, [4, 5]⟩,
  ⟨GateOp.or, [1, 12]⟩,
  ⟨GateOp.or, [2, 12]⟩,
  ⟨GateOp.or, [6, 9]⟩,
  ⟨GateOp.or, [6, 10]⟩,
  ⟨GateOp.or, [8, 9]⟩,
  ⟨GateOp.or, [11, 17]⟩,
  ⟨GateOp.and, [0, 18]⟩,
  ⟨GateOp.and, [13, 7]⟩,
  ⟨GateOp.and, [14, 16]⟩,
  ⟨GateOp.and, [3, 15]⟩,
  ⟨GateOp.and, [12, 11]⟩,
  ⟨GateOp.or, [19, 20]⟩,
  ⟨GateOp.or, [24, 21]⟩,
  ⟨GateOp.or, [25, 22]⟩,
  ⟨GateOp.or, [26, 23]⟩
    ],
    output := 27 }

lemma wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma wit_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.AO2_Lmeta68644

theorem PEqualNP.Outside.L_meta_68644 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55618900140 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.AO2_Lmeta68644.wit, PEqualNP.Outside.AO2_Lmeta68644.wit_mono, PEqualNP.Outside.AO2_Lmeta68644.wit_rb, by decide, by decide +kernel⟩
