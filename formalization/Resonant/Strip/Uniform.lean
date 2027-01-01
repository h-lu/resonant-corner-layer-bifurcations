module
public import Resonant.Strip.Frame

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field} {H : Frame M}


lemma Frame.uc (H : Frame M) (hb : 0 < M.b p.1 p.2) (hc : 0 < M.c p.1 p.2) :
    0 < M.U p.1 p.2 ∧ ContDiffAt ℝ ∞ (Function.uncurry M.U) p := by
  have hr := H.rho
  have ha := H.pos p.2
  have hp : 0 < (M.a p.2)^2*M.c p.1 p.2 /
      (M.ρ * (M.b p.1 p.2)^(if M.toroidal then 1 else 2 : ℕ)) := by positivity
  refine ⟨Real.sqrt_pos.mpr hp,?_⟩
  exact ((((H.sm.comp contDiff_snd).pow 2).contDiffAt.mul (H.cs hc)).div
    (contDiffAt_const.mul (H.bs.contDiffAt.pow _)) (mul_pos hr (pow_pos hb _)).ne').sqrt hp.ne'

lemma Frame.near (H : Frame M) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < M.b (t*M.a x) x ∧ 0 < M.c (t*M.a x) x := by
  let f (p : Plane) := (p.1*M.a p.2,p.2)
  have hf : Continuous f := (continuous_fst.mul (H.sm.continuous.comp continuous_snd)).prodMk continuous_snd
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Icc 0 period, 0 < M.b (t*M.a x) x ∧ 0 < M.c (t*M.a x) x := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro x _
    have hb : 0 < Function.uncurry M.b (f (0,x)) := by simp [f,Frame.zero_b,H.pos]
    have hc : 0 < Function.uncurry M.c (f (0,x)) := by simp [f,H.zero_c]
    have hbc := (H.bs.continuous.comp hf).continuousAt (x := (0,x))
    have hcc := (H.cs (p := f (0,x)) hc).continuousAt.comp hf.continuousAt
    exact (hbc.eventually (lt_mem_nhds hb)).and (hcc.eventually (lt_mem_nhds hc))
  filter_upwards [he] with t ht x
  let P := fun x => 0 < M.b (t*M.a x) x ∧ 0 < M.c (t*M.a x) x
  have hp : Function.Periodic P period := by
    intro z
    simp only [P,H.per z,H.bp _ z,H.cp _ z]
  obtain ⟨y,hy,hxy⟩ := hp.exists_mem_Ico₀ positive x
  exact Eq.mpr hxy (ht y (Ico_subset_Icc_self hy))

lemma shrink : Tendsto (fun h => h * (2*Rlog h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).pow 2).const_mul 2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hx : 0 < t := ht
  rw [Rlog,one_div t,Real.log_inv,neg_sq,mul_pow,← Real.rpow_mul_natCast hx.le]
  norm_num
  ring

lemma log_pos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < Rlog h := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hh h₁
  have hp : 0 < h := hh
  exact sq_pos_of_pos (Real.log_pos ((one_lt_div hp).mpr (show h < 1 from h₁)))


end Corner.Strip
