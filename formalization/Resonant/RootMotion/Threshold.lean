module
public import Resonant.RootMotion.Nearby

@[expose] public noncomputable section
namespace Corner.RootMotion
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)

variable {I : Set ℝ}

def exceptional (F : ℝ → E k → E k) (r : ℝ) (I : Set ℝ) :=
  {t ∈ I | ¬clean F r t}

lemma threshold (hs : Slice F r t) (hm : Mild F r t)
    (hc : ¬ ∀ᶠ s in 𝓝[I] t, (j < number F r t ↔ j < number F r s)) :
    ¬clean F r t ∧ (j = base F r t ∨ j = base F r t + 1) := by
  have hl := hs.bounds hm
  have h := hl.self_of_nhds
  have hk : base F r t ≤ j ∧ j < base F r t + cap F r t := by
    by_contra he
    apply hc
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with s hs
    omega
  unfold cap at hk
  split at hk <;> grind

lemma thresholds (hc : IsPreconnected I) (ht : ∀ t ∈ I, Slice F r t)
    (hm : ∀ t ∈ I, Mild F r t) (ha : a ∈ I) (hb : b ∈ I) :
    Ico (number F r b) (number F r a) ⊆
      base F r '' exceptional F r I ∪ (fun t => base F r t + 1) '' exceptional F r I := by
  intro j hj
  obtain ⟨t,hi,he⟩ := switch (P := fun s => j < number F r s) hc ha hb hj.2 (not_lt.mpr hj.1)
  obtain ⟨hne,hl|hr⟩ := threshold (ht t hi) (hm t hi) he
  · exact .inl ⟨t,⟨hi,hne⟩,hl.symm⟩
  · exact .inr ⟨t,⟨hi,hne⟩,hr.symm⟩

theorem drift (hc : IsPreconnected I) (ht : ∀ t ∈ I, Slice F r t)
    (hm : ∀ t ∈ I, Mild F r t) (ha : a ∈ I) (hb : b ∈ I)
    (hf : (exceptional F r I).Finite) :
    number F r a ≤ number F r b + 2 * (exceptional F r I).ncard := by
  have he := thresholds hc ht hm ha hb
  have hl := (ncard_le_ncard he ((hf.image _).union (hf.image _))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add (ncard_image_le hf) (ncard_image_le hf)))
  rw [ncard_Ico_nat] at hl
  omega

theorem four (hc : IsPreconnected I) (ht : ∀ t ∈ I, Slice F r t)
    (hm : ∀ t ∈ I, Mild F r t) (ha : a ∈ I) (hb : b ∈ I)
    (h : number F r b + 7 ≤ number F r a) : 4 ≤ (exceptional F r I).encard := by
  by_cases hf : (exceptional F r I).Finite
  · have he := drift hc ht hm ha hb hf
    rw [← hf.cast_ncard_eq]
    exact_mod_cast (show 4 ≤ (exceptional F r I).ncard by omega)
  rw [Set.Infinite.encard_eq hf]
  exact le_top

end Corner.RootMotion
