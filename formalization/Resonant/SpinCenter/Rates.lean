module
public import Resonant.SpinCenter.Root

@[expose] public noncomputable section
namespace Corner.SpinCenter
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow Ready Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open SpinZero (Hit)
open Centers (energy energy_eq)
open Away (Cost Rate)
variable {s x y r B A : ℝ} {f : Line} {W V : ι → ℝ}

lemma Anchor.down (G : Anchor R L N J W) : Tendsto W R.l (𝓝[>] 0) := by
  intro I hI
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ I := hI
  exact ((across (R := R) he).and G.local_mem).mono fun _ hi => hi.1 _ hi.2

lemma Anchor.ratio (G : Anchor R L N J W) :
    ∀ᶠ i in R.l, R.h i/2 < W i ∧ W i < 2*R.h i := by
  filter_upwards [G.local_mem,R.down.eventually (Ioo_mem_nhdsGT (half_pos one_pos))]
    with i hi hh using small hh hi

lemma Anchor.gap (G : Anchor R L N J W) (hc : 0 < c) :
    ∀ᶠ i in R.l, 4*R.h i^(9:ℝ) ≤ c * W i ^ 8 := by
  filter_upwards [G.ratio,R.pos,R.zero.eventually (ge_mem_nhds (by positivity : 0 < c/1024))]
    with i hi hp hh
  rw [show (9:ℝ) = (9:ℕ) by norm_num,Real.rpow_natCast]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (half_pos hp).le hi.1.le 8) hc.le)
  linarith [mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le 8)]

lemma Anchor.absorb (G : Anchor R L N J W) (ha : 0 < a) (hj : K < (j:ℝ)) :
    ∀ᶠ i in R.l, 2*(a*W i^j*2^4) ≤ R.h i^K := by
  filter_upwards [G.ratio,R.pos,R.down.eventually (CubicDecay.absorb (32*a*2^j) hj)]
    with i hi hp hh
  apply le_trans _ hh
  calc
    _ ≤ 2*(a*(2*R.h i)^j*2^4) := by
      have ht := (half_pos hp).trans hi.1
      gcongr
      exact hi.2.le
    _ = _ := by rw [mul_pow]; ring

def Values (v : Normal) (M : Cylinder) (ψ : Traveling) (t : ℝ) (n m : ℕ) (α β : ℂ) (Q : ℝ) :=
  RealQuartic v M t m (twoWave (ψ t n m) α β) Q

lemma Anchor.main (G : Anchor R L N J W) (hi : Interaction v M L ψ)
    (K : ℝ) : ∀ᶠ i in R.l, ∃ B C : ℝ,
      4*R.h i^(9:ℝ) ≤ B ∧ 4*R.h i^(9:ℝ) ≤ |B+C| ∧
      ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ∃ Q,
        Values v M ψ (W i) (N i) (J i) α β Q ∧
        2*|Q-quartic B C α β| ≤ R.h i^K := by
  obtain ⟨b,hb,c,hc,B,C,hgap,hlim,herr,_⟩ := hi
  obtain ⟨_,_,_,_,_,hb⟩ := hb
  obtain ⟨j,hj⟩ := exists_nat_gt (max K 0)
  obtain ⟨a,ha,he⟩ := herr j ((le_max_right _ _).trans_lt hj)
  have hd := R.rpow (by norm_num : (0:ℝ)<9)
  filter_upwards [G.center,G.down.eventually hgap,G.down.eventually (hlim _ (half_pos hb)),
    G.down.eventually he,G.gap hc,G.absorb ha ((le_max_left _ _).trans_lt hj),
    G.down.eventually eventually_mem_nhdsWithin,hd.eventually (ge_mem_nhds (by positivity : 0 < b/8))] with i hh h₁ h₂ h₃ hg hu hp hv
  refine ⟨B _ _ _,C _ _ _,?_,hg.trans (h₁ _ _ hh).2.1,?_⟩
  · linarith [(abs_le.mp (h₂ _ _ hh)).1]
  intro α β hα hβ
  obtain ⟨Q,hQ,hx⟩ := h₃ _ _ hh α β
  refine ⟨Q,hQ,le_trans (mul_le_mul_of_nonneg_left hx zero_le_two) ?_⟩
  rw [Real.rpow_natCast]
  change 0 < W i at hp
  apply le_trans _ hu
  gcongr
  linarith

end Corner.SpinCenter
