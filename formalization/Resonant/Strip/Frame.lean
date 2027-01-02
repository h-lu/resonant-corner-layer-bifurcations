module
public import Resonant.Meridian.Expansion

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


abbrev Plane := ℝ × ℝ
abbrev Field := Plane → ℝ

def Periodic (F : Field) := ∀ z, Function.Periodic (fun x => F (z,x)) period

lemma deriv_periodic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ → Y} (hp : Function.Periodic F period) : Function.Periodic (deriv F) period := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f x) (funext hp)

structure Frame (M : Cylinder) : Prop where
  rho : 0 < M.ρ
  ga : ContDiff ℝ ∞ M.γ
  gp : Function.Periodic M.γ period
  ns : ContDiff ℝ ∞ M.n
  np : Function.Periodic M.n period
  sm : ContDiff ℝ ∞ M.a
  per : Function.Periodic M.a period
  pos : ∀ x, 0 < M.a x
  speed : ∀ x, ‖deriv M.γ x‖ = M.a x / M.ρ
  cut : Cut M.cutoff 2
  range : ∀ s, 0 ≤ M.cutoff s ∧ M.cutoff s ≤ 1

lemma frame (hm : ModelSmooth M) : Frame M := by
  obtain ⟨hr,_,hg,ha,hp,hv,_,_,_,hc,_,hh,_⟩ := hm
  exact ⟨hr,(hg _ (by simp)).1,(hg _ (by simp)).2,(hg _ (by simp)).1,(hg _ (by simp)).2,
    ha,hp,fun x => (hv x).1,fun x => (hv x).2,hc,fun t => ⟨(hh t).1,(hh t).2.1⟩⟩

namespace Frame

variable (H : Frame M)
include H

lemma gp' : Function.Periodic (deriv M.γ) period := deriv_periodic H.gp
lemma np' : Function.Periodic (deriv M.n) period := deriv_periodic H.np
lemma ap' : Function.Periodic (deriv M.a) period := deriv_periodic H.per
lemma ga' : ContDiff ℝ ∞ (deriv M.γ) := (contDiff_infty_iff_deriv.mp H.ga).2
lemma ns' : ContDiff ℝ ∞ (deriv M.n) := (contDiff_infty_iff_deriv.mp H.ns).2
lemma sm' : ContDiff ℝ ∞ (deriv M.a) := (contDiff_infty_iff_deriv.mp H.sm).2

lemma nz (x : ℝ) : 0 < ‖deriv M.γ x‖ := (H.speed x).symm ▸ div_pos (H.pos _) H.rho

lemma bp (r : ℝ) : Function.Periodic (M.b r) period := by
  intro x
  simp only [Cylinder.b,H.per x,H.np x]

lemma cp (r : ℝ) : Function.Periodic (M.c r) period := by
  intro x
  simp only [Cylinder.c,H.gp' x,H.np' x]

lemma up (r : ℝ) : Function.Periodic (M.U r) period := by
  intro x
  simp only [Cylinder.U,H.per x,H.bp r x,H.cp r x]

omit H in
lemma zero_b (x : ℝ) : M.b 0 x = M.a x := by simp [Cylinder.b]
lemma zero_c (x : ℝ) : M.c 0 x = 1 := by simp [Cylinder.c,(H.nz x).ne']

lemma bs : ContDiff ℝ ∞ (Function.uncurry M.b) := by
  have ha := H.sm
  have hn := H.ns
  unfold Function.uncurry Cylinder.b
  split_ifs
  · exact (ha.comp contDiff_snd).add (contDiff_fst.mul ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : E 2 →L[ℝ] ℝ).contDiff.comp (hn.comp contDiff_snd)))
  · exact ha.comp contDiff_snd

lemma cs (h : 0 < M.c p.1 p.2) : ContDiffAt ℝ ∞ (Function.uncurry M.c) p := by
  have h₁ := H.ga'
  have h₂ := H.ns'
  have h₃ : deriv M.γ p.2 + p.1 • deriv M.n p.2 ≠ 0 := by
    intro he
    simp [Cylinder.c,he] at h
  have hu : ContDiff ℝ ∞ (fun r : Plane => deriv M.γ r.2 + r.1 • deriv M.n r.2) := by fun_prop
  exact (hu.contDiffAt.norm ℝ h₃).div
    ((h₁.comp contDiff_snd).contDiffAt.norm ℝ (norm_pos_iff.mp (H.nz _))) (H.nz _).ne'

end Frame


end Corner.Strip
