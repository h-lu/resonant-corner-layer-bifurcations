module
public import Resonant.PoleGap.Slope

@[expose] public noncomputable section
namespace Corner.PoleGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}

open Azimuth (small_pow)
open InverseSquare (span)

def Hit (L : Levels) (h : ℝ) (n m : ℕ) (σ : Bool) := |L h n m σ| ≤ h^4

lemma narrow (he : LevelLaw v M L c C h) (ht : M.toroidal = true) (hz : betaZero v M = 0)
    (hh : h ∈ Ioc (0:ℝ) 1) (hc : h^4 ≤ c) (hu : Hit L h n m σ) :
    |energy v M n m h| ≤ (C+1)*h^2 := by
  have hn : NearEnergy v M L c h n m := ⟨.inl ht,.inr ⟨σ,le_trans hu hc⟩⟩
  have hb := he.2.2 n m hn σ
  rw [comparison,hz,show avg 0 = 0 by simp [avg],mul_zero,add_zero,abs_sub_comm] at hb
  have hk : h^4 ≤ h^2 := pow_le_pow_of_le_one hh.1.le hh.2 (by decide)
  rw [add_mul,one_mul]
  simpa using (abs_sub_le (energy v M n m h) (L h n m σ) 0).trans
    (add_le_add hb (show |L h n m σ-0| ≤ h^2 by rw [sub_zero]; exact le_trans hu hk))

lemma band (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m σ, Hit L h n m σ →
      |energy v M n m h| ≤ C*h^2 := by
  have hz := hw.2.1 ht
  obtain ⟨c,hc,C,hC,ε,hε,p,_,he,_⟩ := hw.2.2
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds hε),
    Azimuth.small.eventually (gt_mem_nhds zero_lt_one),small_pow (k := 4) (by decide) hc]
    with h hp he' h1 hc' n m σ hu
  exact narrow (he _ ⟨hp,he'⟩).1 ht hz ⟨hp,le_of_lt h1⟩ (le_of_lt hc') hu



lemma bridge (hf : Rising f c ε) (hc : 0 < c) (he : h^4 < c/4)
    (hh : h ∈ Ioo 0 ε) (hx : x ∈ Ioo 0 ε) (hz : f x = 0) (hb : |f h| ≤ h^4) :
    |x-h| * c ≤ 4*x*h^4 ∧ h ≤ 2*x := by
  have hs : |f x| ≤ h^4 := by rw [hz,abs_zero]; positivity
  have h₀ := hh.1
  have hx₀ := hx.1
  rcases le_total x h with hl|hl
  · have hu := span hf hc (by linarith : h^4 < c) hx hh hl hs hb
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    have hw : h ≤ 2*x := by
      apply le_of_mul_le_mul_right _ hc
      linarith only [hu,mul_lt_mul_of_pos_left he h₀]
    exact ⟨by linarith only [hu,mul_le_mul_of_nonneg_right hw (show 0 ≤ h^4 by positivity)],hw⟩
  have hu := span hf hc (by linarith : h^4 < c) hh hx hl hb hs
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact ⟨hu.trans (by gcongr; norm_num),by linarith⟩

lemma square_distance (hc : 0 < c) (hh : 0 < h) (hx : 0 < x)
    (hu : |x-h| * c ≤ 4*x*h^4) (hb : h ≤ 2*x) :
    |(x^2)⁻¹ - (h^2)⁻¹| ≤ 12/c*h^2 := by
  have he : |(x^2)⁻¹ - (h^2)⁻¹| = |x-h| * (x+h)/(x^2*h^2) := by
    rw [abs_sub_comm,show (h^2)⁻¹ - (x^2)⁻¹ = (x-h)*(x+h)/(x^2*h^2) by field_simp; ring,
      abs_div,abs_mul,abs_of_pos (add_pos hx hh),abs_of_pos (by positivity : 0 < x^2*h^2)]
  rw [he,div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc,
    mul_right_comm]
  exact (mul_le_mul hu (show x+h ≤ 3*x by linarith) (by positivity) (by positivity)).trans_eq
    (by ring)

lemma controls (R : Roots v K U H j C) (D : ModeGap.Setting v S M (U M.ρ) ψ)
    (hk : M.ρ ∈ K) :
    ∃ A > 0, ∃ B > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m σ, Hit (U M.ρ) h n m σ →
      j ≤ n+m ∧ h * ↑(n+m+1) ≤ B ∧ |energy v M n m h| ≤ v.a/64 ∧
      |inverse (H n m σ) M.ρ - (h^2)⁻¹| ≤ A*h^2 := by
  have ha := D.cal.a_pos
  have hp := D.smooth.1
  obtain ⟨ε,r,b,hr⟩ := control ha D.waves
  obtain ⟨k,hk'⟩ := R.small ha hp hk hr.interval
  obtain ⟨c,hc,hb⟩ := band D.torus D.waves
  have ht := hr.width
  let a := Real.sqrt (v.a/2) / max M.ρ 1
  have h₁ : 0 < a := by unfold a; positivity
  have he : Tendsto (fun h : ℝ => h * ↑(max j k)) (𝓝[>] 0) (𝓝 0) := by
    simpa using Azimuth.small.mul_const (↑(max j k):ℝ)
  refine ⟨12/r,by positivity,2 * Real.sqrt (2*v.a) / min M.ρ 1 + 1,by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds hr.interval),
    small_pow (k := 4) (by decide) (show 0 < r/4 by positivity),hb,
    small_pow (k := 2) (by decide) (show 0 < v.a/64/c by positivity),
    Azimuth.small.eventually (Iic_mem_nhds zero_lt_one),he.eventually (gt_mem_nhds h₁)]
    with h hh hε hu hd hs hw hq n m σ hx
  change 0 < h at hh
  have hl := (hd n m σ hx).trans ((lt_div_iff₀' hc).mp hs).le
  obtain ⟨hl₁,hl₂⟩ := Azimuth.bound_freq ha ⟨hh,hw⟩ hp (hl.trans (by linarith only [ha]))
  have hz : max j k ≤ n+m := by
    exact_mod_cast (lt_of_mul_lt_mul_left (lt_of_lt_of_le hq hl₁) hh.le).le
  refine ⟨(le_max_left ..).trans hz,hl₂,hl,?_⟩
  obtain ⟨hf,hg⟩ := hk' n m ((le_max_right ..).trans hz) σ
  obtain ⟨ht₁,ht₂⟩ := bridge (hr.rises n m (.inl D.torus) σ) ht hu ⟨hh,hε⟩ hf hg hx
  exact square_distance ht hh hf.1 ht₁ ht₂

end Corner.PoleGap
