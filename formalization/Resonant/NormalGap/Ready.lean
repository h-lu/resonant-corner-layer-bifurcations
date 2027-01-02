module
public import Resonant.NormalGap.Taper
public import Resonant.Velocity.Jets

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
structure Ready (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (χ : Line) (γ ε h : ℝ) (k : Line) : Prop where
  cut : Cut k d.r₀
  cap : ∀ r, |k r| ≤ 1
  slow : ∀ y ∈ d.surface, ∀ r ∈ window d,
    h * |deriv (localized d y k) r| ≤ ε * halfJac d y r
  high : ∀ y ∈ d.surface, ∀ r ∈ window d, Z d U h (d.atR y r) < γ → k r = 1
  model : ∀ y ∈ d.surface, ∀ r ∈ window d, k r ≠ 0 →
    |Z d U h (d.atR y r) - 2*W₀ v d D y (r/h)| ≤ ε
  lost : ∀ y ∈ d.surface, (∫ r in window d, ((k r - χ r)*bare v d h y r)^2) ≤ ε

lemma near_low (hu : Counting.Lower d U c C h) (hb : Virial.Bounds T B) (hy : y ∈ d.surface)
    (hr : r ∈ window d) (hz : Z d U h (d.atR y r) < γ) :
    |r/h| ≤ B*((γ+C)/c) := by
  have hx := RefBuild.at_band hu.geom T hy (abs_le.mpr hr)
  have h₁ := hb.near _ hx
  rw [(T.inverse _ hy r (short T hr)).1] at h₁
  have h₂ := (hu.low _ hx.1).trans hz.le
  rw [weight] at h₂
  rw [abs_div,abs_of_pos hu.pos]
  refine (div_le_div_of_nonneg_right h₁ hu.pos.le).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hb.pos.le
  apply (le_div_iff₀ hu.small).mpr
  linarith only [h₂,hu.small]

lemma near_support (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hp : 0 < ρ)
    (hr : taper χ ρ h r ≠ 0) (hR : h*(d.r₀/ρ)^2 ≤ 1) :
    |r/h| ≤ d.r₀/ρ ∧ |h*(r/h)| ≤ Real.sqrt h := by
  have ht : |ρ*(r/h)| ≤ d.r₀ := abs_le.mpr (Ioo_subset_Icc_self (hc.cut.2.2.2
    (subset_tsupport χ hr)))
  rw [abs_mul,abs_of_pos hp,mul_comm] at ht
  have he := (le_div_iff₀ hp).mpr ht
  refine ⟨he,(Real.le_sqrt (abs_nonneg _) hh.le).mpr ?_⟩
  rw [sq_abs,mul_pow]
  have hl := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hl
  calc
    _ ≤ h^2 * (d.r₀/ρ)^2 := mul_le_mul_of_nonneg_left hl (sq_nonneg h)
    _ = h*(h*(d.r₀/ρ)^2) := by ring
    _ ≤ h := mul_le_of_le_one_right hh.le hR

lemma tiny_mul (hx : 0 < ε) (A : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t*A ≤ ε := by
  have ht : Tendsto (fun t : ℝ => t*A) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).mul_const A
  exact ht.eventually (ge_mem_nhds hx)



lemma ready (hv : Calibrated v) (hd : Geometry d) (hu : Reference v d D U)
    (hc : Cutoff χ d.r₀ a) (γ : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ k, Ready v d D U χ γ ε h k := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨B,hb⟩ := scales hd
  obtain ⟨P,hP⟩ := Virial.bounds hd T
  obtain ⟨J,hJ⟩ := jac_bound hd
  obtain ⟨K,_,hk⟩ := cut_deriv hc.cut
  obtain ⟨W,he⟩ := hu.2.2.2.1
  obtain ⟨M,hM,hm⟩ := jets he
  obtain ⟨c,_,C,_,hz⟩ := Counting.lower hd hu.1 hu.2.2.1
  have h₀ := tiny_mul hε (K+J)
  have hi : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ρ,hρ,h₁,h₂,h₃⟩ := (hi.and (h₀.and
        ((tiny_mul hc.pos (P*((γ+C)/c))).and (tiny_mul hε (leakage v a B))))).exists
  filter_upwards [hz,hm,Ioo_mem_nhdsGT hρ.1,tiny_mul one_pos ((d.r₀/ρ)^2),
    tiny_mul hε (M*(1+(d.r₀/ρ)^2))] with h hz hm hh h₄ h₅
  refine ⟨taper χ ρ h,⟨hc.cut.1,taper_reg hc.cut _ _,?_,taper_support hc.cut hh.1 hh.2⟩,
    taper_bound hc _ _,?_,?_,?_,?_⟩
  · have ht : Continuous (fun r : ℝ => ρ*(r/h)) :=
      continuous_const.mul (continuous_id.div_const _)
    exact (show Tendsto (fun r : ℝ => ρ*(r/h)) (𝓝 0) (𝓝 0) by
      simpa using ht.tendsto 0).eventually hc.cut.2.2.1
  · intro y hy r hr
    refine (taper_cost hd hy hr hc hJ hk hh.1 hρ.1).trans
      (mul_le_mul_of_nonneg_right ?_ (half_pos hd hy hr).le)
    linarith only [h₁,mul_le_mul_of_nonneg_right hh.2.le hJ.pos.le]
  · intro y hy r hr hl
    apply hc.on
    rw [abs_mul,abs_of_pos hρ.1]
    exact (mul_le_mul_of_nonneg_left (near_low hz hP hy hr hl) hρ.1.le).trans h₂
  · intro y hy r _ hne
    obtain ⟨hl,hs⟩ := near_support hc hh.1 hρ.1 hne h₄
    have hv' := hm.value _ hy _ hs
    rw [jet_eq he hy,mul_div_cancel₀ _ hh.1.ne'] at hv'
    refine hv'.trans ?_
    have hl' := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hl'
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl')
      (mul_nonneg hM.le hh.1.le)).trans ?_
    linarith only [h₅]
  intro y hy
  exact (leak hv hd hy hb hc hh.1 hh.2.le).trans
    ((mul_le_mul_of_nonneg_right (pow_le_of_le_one hρ.1.le hρ.2.le (by decide : (2:ℕ) ≠ 0))
      (leakage_nonneg _ hc.pos hb.pos)).trans h₃)


end Corner.NormalGap
