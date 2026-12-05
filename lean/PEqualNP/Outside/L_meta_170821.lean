import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170821_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170821_aux

theorem PEqualNP.Outside.L_meta_170821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446603890271953056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170821_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170821_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
