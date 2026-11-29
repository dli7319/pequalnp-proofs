import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74921

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.and, [2, 9]⟩,
      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.and, [3, 8]⟩,
      ⟨GateOp.or, [10, 13]⟩,
      ⟨GateOp.and, [1, 9]⟩,
      ⟨GateOp.and, [4, 7]⟩,
      ⟨GateOp.or, [12, 15]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.and, [18, 19]⟩,
      ⟨GateOp.or, [11, 20]⟩,
      ⟨GateOp.or, [16, 21]⟩,
      ⟨GateOp.or, [14, 17]⟩,
      ⟨GateOp.or, [22, 23]⟩,
      ⟨GateOp.not, [24]⟩]
    output := 25 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 16 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081061 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74921

theorem PEqualNP.Outside.L_meta_74921 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081061 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74921.C, PEqualNP.Outside.L_meta_74921.fanInTwo_C, PEqualNP.Outside.L_meta_74921.readsBack_C, PEqualNP.Outside.L_meta_74921.size_C, PEqualNP.Outside.L_meta_74921.rep_C⟩
