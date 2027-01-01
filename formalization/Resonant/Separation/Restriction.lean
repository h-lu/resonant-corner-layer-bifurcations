module
public import Resonant.Separation.Persistence

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

lemma subset {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S S' : Set Y} {F : ℝ → Y → Z} {b : ℝ}
    (h : FirstJet S F k b) (hs : S' ⊆ S) : FirstJet S' F k b := by
  obtain ⟨v,hv,hh⟩ := h
  refine ⟨v,⟨fun _ hx => hv.1 _ (hs hx),fun e he => ?_⟩,fun _ hx => hh _ (hs hx)⟩
  exact (hv.2 e he).mono fun _ ha _ hx => ha _ (hs hx)

lemma smaller {Ω : Set (E N)} {g : RealPath N} {b : ℝ}
    (h : RealJetBounds Ω H T p g k b) (ht : H^P ≤ H^p) (hw : H^W ≤ H^T) :
    RealJetBounds Ω H W P g k b := by
  have hi : timeBox H P ⊆ timeBox H p := Icc_subset_Icc (neg_le_neg ht) ht
  have hj : timeBox H W ⊆ timeBox H T := Icc_subset_Icc (neg_le_neg hw) hw
  have h₁ := Set.prod_mono hi (Set.Subset.refl (closure Ω))
  have h₂ := Set.prod_mono hi hj
  obtain ⟨ha,hb,hc,hd,he,hg⟩ := h
  exact ⟨subset ha h₁,subset hb h₁,subset hc hi,subset hd h₁,subset he
    (Set.prod_mono h₂ (Set.Subset.refl (closure Ω))),subset hg h₂⟩

lemma reduced (s : Paths B R L A₀ T p f) (hP : p ≤ P) (hW : T ≤ W)
    (hr : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ times R P i,
      Minimum ((f i).data a) ((f i).ref a) (R.h i) t (R.h i^W) ((f i).graph a)) :
    Paths B R L A₀ W P f := by
  refine ⟨s.power.trans_le hP,?_,fun k => ?_⟩
  · filter_upwards [s.rect,hr,R.scale] with i hi hj hs
    filter_upwards [hi,hj] with a ha hb
    have ht := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hP
    refine ⟨ha.1,ha.2.1,ha.2.2.1,fun t h => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := ha.2.2.2 t
      (Icc_subset_Icc (neg_le_neg ht) ht h)
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,hb _ h⟩
  obtain ⟨C,hc,h⟩ := s.bounds k
  refine ⟨C,hc,?_⟩
  filter_upwards [h,R.scale] with i hi hs
  exact smaller hi (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hP)
    (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hW)

lemma shorten (s : Paths B R L A₀ T p f) (hP : p ≤ P) : Paths B R L A₀ T P f := by
  apply reduced s hP le_rfl
  filter_upwards [s.slices,R.scale] with i hi hs
  have ht := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hP
  exact hi.mono fun _ ha _ h => (ha _ (Icc_subset_Icc (neg_le_neg ht) ht h)).minimum
end Corner.Separation
