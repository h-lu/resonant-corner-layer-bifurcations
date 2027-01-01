module
public import Resonant.Directional.Mean

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


structure Slice (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N)
    (H L T t : ℝ) : Prop where
  domain : d.Ω = B.d.Ω
  hp : Smooth d.closed d.p
  hq : Smooth d.closed d.q
  pos : 0 < H
  neu : Neumann d (U (timeH H t))
  reg : ∀ x ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry U) (timeH H t,x)
  frame : ContinueMode d U H t χ
  center : |χ.b t| < H^L/8
  gap : ∀ l, Level d (timeH H t) (U (timeH H t)) l → l ≠ χ.b t → 3*H^L/4 ≤ |l|
  smooth : ContDiffAt ℝ ∞ χ.m t
  minimum : Minimum d U H t (H^T) χ

lemma slice {f : RealPath N}
    (h : RealRectangle B.d.Ω H L A₀ T p f a) (hp : 0 < H) (ht : t ∈ timeBox H p) :
    Slice B (f.data a) (f.ref a) (f.graph a) H L T t := by
  obtain ⟨hΩ,hm,hq,he⟩ := h
  obtain ⟨hn,hr,hc,hb,_,hg,hs,hv⟩ := he _ ht
  exact ⟨hΩ,hm,hq,hp,hn,hr,hc,hb,hg,hs,hv⟩

namespace Slice
variable (s : Slice B d U χ H L T t)
include s

lemma closed : d.closed = B.d.closed := congrArg closure s.domain
lemma time : 0 < timeH H t := mul_pos s.pos (Real.exp_pos _)
lemma vector_joint : JointAt B χ.ψ t := fun _ hx => s.frame.2.1 _ (s.closed.symm ▸ hx)

lemma potential : JointAt B (fun y => Z d U (timeH H y)) t := by
  intro x hx
  rw [← s.closed] at hx
  have h₁ := (s.hp x hx).comp (f := Prod.snd) (timeH H t,x) contDiffAt_snd
  have h₂ : ContDiffAt ℝ ∞ (Function.uncurry (Z d U)) (timeH H t,x) :=
    (contDiffAt_const.mul ((s.reg x hx).sub h₁)).div contDiffAt_fst s.time.ne'
  exact h₂.comp (f := fun z : ℝ × E N => (timeH H z.1,z.2)) (t,x)
    (((time_smooth H).contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma error : JointAt B (fun y => residual d U (timeH H y)) t := by
  intro x hx
  rw [← s.closed] at hx
  have hu := s.reg x hx
  have hp := (s.hp x hx).comp (f := Prod.snd) (timeH H t,x) contDiffAt_snd
  have hq := (s.hq x hx).comp (f := Prod.snd) (timeH H t,x) contDiffAt_snd
  have he : ContDiffAt ℝ ∞ (Function.uncurry (residual d U)) (timeH H t,x) :=
    ((((contDiffAt_fst.pow 3).neg.mul (lap_joint hu)).add
      ((hu.sub hp).pow 2)).sub (hq.pow 2)).div (contDiffAt_fst.pow 2) (pow_ne_zero _ s.time.ne')
  exact he.comp (f := fun z : ℝ × E N => (timeH H z.1,z.2)) (t,x)
    (((time_smooth H).contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma graph (hx : |x| ≤ H^T) : ScalarGraph d U H t x χ := s.minimum.2.1 x hx
lemma wave_classical (hx : |x| ≤ H^T) : ClassicalField d (χ.w t x) :=
  plus_field (smul_field s.frame.2.2.1.1 _) (s.graph hx).1

lemma correction_reg (hx : |x| ≤ H^T) {y : E N} (hy : y ∈ B.d.closed) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × E N => χ.z z.1.1 z.1.2 z.2) ((t,x),y) :=
  ((s.graph hx).2.2.2.2.2.2.1 y (s.closed.symm ▸ hy)).1

end Slice
end Corner.Directional
