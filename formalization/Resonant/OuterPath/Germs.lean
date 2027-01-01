module
public import Resonant.OuterPath.Flux

@[expose] public noncomputable section
namespace Corner.OuterPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}
variable {M : Setup N} {b : ι → Spot M.P}


/-- Equality near each space-time point. The neighbourhood works for
the entire line profile, including both signs of the line variable. -/
def EqualNear (M : Setup N) (W H : Profile N) :=
  ∀ c : Sample.Path N, c.base.d ∈ M.P.S → ∀ z : ℝ × E N, z.2 ∈ off c.base.d →
    along W c =ᶠ[𝓝 z] along H c

namespace EqualNear
variable {U V : Profile N}

lemma refl (M : Setup N) (W : Profile N) : EqualNear M W W := fun _ _ _ _ => .rfl
lemma symm (h : EqualNear M W H) : EqualNear M H W := fun _ hc _ hx => (h _ hc _ hx).symm
lemma trans (h : EqualNear M W H) (g : EqualNear M H U) : EqualNear M W U :=
  fun _ hc _ hx => (h _ hc _ hx).trans (g _ hc _ hx)
lemma add (h : EqualNear M W H) (g : EqualNear M U V) : EqualNear M (W+U) (H+V) :=
  fun _ hc _ hx => (h _ hc _ hx).add (g _ hc _ hx)
lemma mul (h : EqualNear M W H) (g : EqualNear M U V) : EqualNear M (W*U) (H*V) :=
  fun _ hc _ hx => (h _ hc _ hx).mul (g _ hc _ hx)

lemma space (h : EqualNear M W H) (hc : c.base.d ∈ M.P.S) (t : ℝ) :
    Germ (off c.base.d) (W (c.run t)) (H (c.run t)) := by
  intro x hx
  exact (continuousAt_const.prodMk (continuousAt_id (x := x))).eventually
    (h c hc (t,x) hx)

lemma dir (h : EqualNear M W H) (u : E N) :
    EqualNear M (fun a => pd (W a) u) (fun a => pd (H a) u) := by
  intro c hc z hz
  filter_upwards [(h _ hc z hz).eventuallyEq_nhds] with w hw
  have he : W (c.run w.1) =ᶠ[𝓝 w.2] H (c.run w.1) :=
    (continuousAt_const.prodMk (continuousAt_id (x := w.2))).eventually hw
  exact PulseBase.pd_local he u

lemma line (h : EqualNear M W H) (j : ℕ) :
    EqualNear M (fun a => rd (W a) j) (fun a => rd (H a) j) :=
  fun _ hc _ hx => (h _ hc _ hx).mono fun _ he => congrArg (iteratedDeriv j) he

end EqualNear

def waveOf (A : Slow N ℝ) (V : Line) : Profile N := fun a => wave (A a) V

inductive Waves (M : Setup N) : Profile N → Prop
  | wave {A : Slow N ℝ} {V : Line} : Stable M A → Modes V → Waves M (waveOf A V)
  | add {W H : Profile N} : Waves M W → Waves M H → Waves M (W+H)
  | congr {W H : Profile N} : Waves M W → EqualNear M W H → Waves M H

namespace Waves
lemma packet (h : Waves M W) (hc : c.base.d ∈ M.P.S) (t : ℝ) :
    Packet (off c.base.d) (W (c.run t)) := by
  induction h with
  | wave hp hv => exact Packet.wave (fun _ hx => hp.smooth hc t hx) hv
  | add _ _ hi hj => exact hi.add hj
  | congr _ he hi => exact hi.congr (he.space hc t)

lemma modes (h : Waves M W) (hc : c.base.d ∈ M.P.S) (hz : z.2 ∈ off c.base.d) :
    ∀ᶠ y in 𝓝 z, Modes (along W c y) := by
  induction h with
  | wave hp hv => exact .of_forall fun _ => Modes.scale _ hv
  | add _ _ hi hj => exact (hi.and hj).mono fun _ h => h.1.add h.2
  | congr _ he hi => filter_upwards [hi,he _ hc z hz] with _ h e using e ▸ h

lemma reg (h : Waves M W) (hc : c.base.d ∈ M.P.S) :
    Reg (univ ×ˢ off c.base.d) (along W c) := by
  induction h with
  | wave hp hv =>
    exact fun z hz t => ((hp.joint c hc z hz.2).comp (f := Prod.fst) (z,t) contDiffAt_fst).mul
      (hv.reg.contDiffAt.comp (f := Prod.snd) (z,t) contDiffAt_snd)
  | add _ _ hi hj => exact hi.add hj
  | congr _ he hi =>
    intro z hz t
    exact (hi _ hz t).congr_of_eventuallyEq
      (((continuousAt_fst : ContinuousAt Prod.fst (z,t)).eventually (he _ hc _ hz.2)).mono
        fun _ h => congrFun h.symm _)

lemma near_reg (h : Waves M W) (hc : c.base.d ∈ M.P.S) (hz : z.2 ∈ off c.base.d) (k : ℕ) :
    ∀ᶠ w in 𝓝 z, ∀ t, ContDiffAt ℝ k (Function.uncurry (along W c)) (w,t) := by
  induction h with
  | wave hp hv =>
    filter_upwards [((hp.joint c hc z hz).of_le (by simp : (k:ℕ∞ω) ≤ ∞)).eventually (by simp)]
      with y hy t
    exact (hy.comp (f := Prod.fst) (y,t) contDiffAt_fst).mul
      ((hv.reg.of_le (by simp : (k:ℕ∞ω) ≤ ∞)).contDiffAt.comp (f := Prod.snd) (y,t)
        contDiffAt_snd)
  | add _ _ hi hj => filter_upwards [hi,hj] with y hy hz t using (hy t).add (hz t)
  | congr _ he hi =>
    filter_upwards [hi,(he _ hc z hz).eventuallyEq_nhds] with y hy hw t
    exact (hy t).congr_of_eventuallyEq
      (((continuousAt_fst : ContinuousAt Prod.fst (y,t)).eventually hw).mono fun z h => congrFun h.symm _)
end Waves


end Corner.OuterPath
