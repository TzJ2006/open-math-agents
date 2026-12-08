import OMAStatements.S_arxiv_2407_19999
import Mathlib

namespace OMA.S_arxiv_2407_19999

private lemma main_proof : ∀ (R M N : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N],
    stableAnnihilator R (M × N) = stableAnnihilator R M ∩ stableAnnihilator R N := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  simp only [Set.mem_inter_iff, stableAnnihilator, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, a, b, hab⟩
    exact ⟨⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, fun x => by simp [hab]⟩,
      ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, fun y => by simp [hab]⟩⟩
  · rintro ⟨⟨n1, a1, b1, h1⟩, ⟨n2, a2, b2, h2⟩⟩
    let e : ((Fin n1 → R) × (Fin n2 → R)) ≃ₗ[R] (Fin (n1 + n2) → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin n1) (Fin n2) R R).symm.trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
    exact ⟨n1 + n2, e.toLinearMap.comp (LinearMap.prodMap a1 a2), (LinearMap.prodMap b1 b2).comp e.symm.toLinearMap, fun ⟨x, y⟩ => by simp [h1, h2]⟩

end OMA.S_arxiv_2407_19999

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := OMA.S_arxiv_2407_19999.main_proof
