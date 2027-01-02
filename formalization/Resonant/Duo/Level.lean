module
public import Resonant.Duo.Pair

@[expose] public noncomputable section
namespace Corner.Duo
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}


lemma aim_le (ha : 0 < v.a) (S : Scale) (t : Param)
    (hb : |h * avg (betaZero v M)| ≤ 1)
    (hn : meridianK M h n ∈ Icc (low v) (high v)) :
    aim (bulk v M h) (h * avg (betaZero v M)) t n + S.d ≤ v.a + 1 + |S.d| := by
  have hh := pow_le_pow_left₀ ((pos_low ha).le.trans hn.1) hn.2 2
  rw [high,Real.sq_sqrt (by positivity)] at hh
  have he := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 t.2.1
  rw [aim,bulk]
  linarith only [hh,he,t.2.2,le_abs_self S.d]

lemma choose_width (hb : 0 < b) (C K : ℝ) :
    ∃ D > 0, 16 * C^2 * (1+K) < D^2 * b := by
  obtain ⟨D,hd,hk⟩ := exists_gt (max (0:ℝ) (16*C^2*(1+K) / b)) |>.imp
    (fun _ h => max_lt_iff.mp h)
  refine ⟨D+1,by positivity,?_⟩
  exact ((div_lt_iff₀ hb).mp hk).trans_le
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg D]) hb.le)

theorem Uniform.quasi (H : Uniform v M S) (ha : 0 < v.a) : Quasi v M S := by
  obtain ⟨b,hb,C,_,he⟩ := H
  obtain ⟨D,hD,hr⟩ := choose_width hb C (v.a + 1 + |S.d|)
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hh.mul_const (avg (betaZero v M))).abs
  have hd := (hh.pow 2).const_mul D
  rw [zero_mul,abs_zero] at ht
  norm_num at hd
  refine ⟨D,hD,?_⟩
  filter_upwards [he,ht.eventually (ge_mem_nhds zero_lt_one),hd.eventually (ge_mem_nhds zero_lt_one)]
    with h hu hx hy δ F t n hn
  have hp := F.valid.hp
  exact Pair.two (P := F.problem t.2 0) (hu t n hn) (F.resolution t.2) (controls F t)
    (by positivity) hy (by positivity) (aim_le ha S t hx hn)
      (by linarith only [mul_lt_mul_of_pos_right hr (pow_pos hp 4)])

theorem Uniform.law (H : Uniform v M S) (hv : Calibrated v) (hm : ModelSmooth M)
    (hf : M.toroidal = false) (hl : Enumerates v M L) (hb : Band.Tube v M)
    (hs : S.L.potential = v.lower) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), LevelLaw v M L c C h :=
  Passage.law hv hm hf hl hb hs (H.quasi hv.2.2.2.2.1)


end Corner.Duo
