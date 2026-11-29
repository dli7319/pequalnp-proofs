import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74959

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [8, 11]⟩,
      ⟨GateOp.not, [5]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.and, [1, 7]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.or, [14, 16]⟩,
      ⟨GateOp.or, [4, 12]⟩,
      ⟨GateOp.or, [15, 17]⟩,
      ⟨GateOp.and, [19, 20]⟩,
      ⟨GateOp.or, [19, 20]⟩,
      ⟨GateOp.not, [21]⟩,
      ⟨GateOp.and, [22, 23]⟩,
      ⟨GateOp.or, [18, 24]⟩]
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

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74959

theorem PEqualNP.Outside.L_meta_74959 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74959.C, PEqualNP.Outside.L_meta_74959.fanInTwo_C, PEqualNP.Outside.L_meta_74959.readsBack_C, PEqualNP.Outside.L_meta_74959.size_C, PEqualNP.Outside.L_meta_74959.rep_C⟩
