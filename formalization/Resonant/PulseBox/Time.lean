module
public import Resonant.PulseWindow.Select

@[expose] public noncomputable section
namespace Corner.PulseBox
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}

open PulseTrack Corner.Germ
variable {δ₀ : ℝ} {ξ : ℝ × ℝ}

variable {X₀ : ι → ℝ}


open PulseWindow

structure Sample (R : Regime ι) (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T : ℝ) (I : ι → ℕ) (π₀ : ι → ControlLine)
    (σ : ι → ℝ) : Prop where
  index : Tendsto I R.l atTop
  scale : ∀ i, R.h i = p.H (I i)
  time : Tendsto σ R.l (𝓝 0)
  ready : ∀ᶠ i in R.l, Ready B V W₀ p A₀ J γ K T (I i) (π₀ i) (σ i)

namespace Sample
variable (s : Sample R B V W₀ p A₀ J γ K T I π₀ σ) (hv : Calibrated v)
include s

lemma frame :
    ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (axis σ i), framed B V W₀ p J γ (I i) (π₀ i) y :=
  s.ready.mono fun _ h => frame_near h.entry

include hv q₀
lemma pot (n k : ℕ) :
    Fields R (axis σ) false n k (fun i => physicalPot B V W₀ p (I i) (π₀ i)) :=
  potential_fields q₀ hv s.index s.scale s.time π₀ n k

lemma err (n k : ℕ) :
    Fields R (axis σ) false n k (fun i => physicalErr B p A₀ (I i) (π₀ i)) :=
  error_fields q₀ hv s.index s.scale s.time π₀ n k

omit hv q₀ in
lemma level_size :
    Cost R false (fun i => PulseTrack.freq B V W₀ p J (I i) (π₀ i) (axis σ i)) := by
  have he : Cost R false (fun i => eigen B V W₀ p J (I i) (π₀ i) (axis σ i)) := by
    refine Cost.of_le (Rate.power R p.L) ?_
    filter_upwards [s.frame] with i hi
    rw [s.scale,Real.norm_eq_abs]
    exact hi.self_of_nhds.margin.center.le.trans (by linarith [hi.self_of_nhds.margin.pos])
  have hh := from_move s.time (inv_sq _)
  simp only [Isolate.move,s.scale] at hh
  simp only [PulseTrack.freq,reduced,div_eq_mul_inv]
  exact he.mul hh

lemma moving :
    Varying R (axis σ) (fun i => physicalPot B V W₀ p (I i) (π₀ i))
      (fun i => PulseTrack.freq B V W₀ p J (I i) (π₀ i))
      (fun i => PulseTrack.wave B V W₀ p J (I i) (π₀ i))
      (fun i => radius (timeH (R.h i) (σ i)) (R.h i ^ p.L)) := by
  have hm := s.ready.mono fun i hi =>
    PulseTrack.smooth q₀ hi.band (π₀ i) (PulseWindow.valid hi.entry).1 (frame_near hi.entry)
  refine ⟨⟨?_,(s.pot q₀ hv 0 0).base.val,s.level_size,radius_cost s.time p.L⟩,
    ?_,hm.mono fun _ h => h.1,hm.mono fun _ h => h.2,s.ready.mono fun _ h => h.stable⟩
  · filter_upwards [s.frame] with i hi
    rw [s.scale]
    have h := hi.self_of_nhds
    exact at_margin h.margin h.unit.fixed h.unit.norm
  exact s.frame.mono fun _ hi => hi.mono fun _ hx => ⟨_,at_margin hx.margin hx.unit.fixed hx.unit.norm⟩

lemma vec (n k : ℕ) :
    Fields R (axis σ) false n k (fun i => PulseTrack.wave B V W₀ p J (I i) (π₀ i)) :=
  (s.moving q₀ hv).spatial (s.pot q₀ hv n) k

lemma freq (n : ℕ) :
    Path R (axis σ) false n (fun i => PulseTrack.freq B V W₀ p J (I i) (π₀ i)) :=
  ((s.moving q₀ hv).jets (s.pot q₀ hv n 0).base).1

lemma eig (n : ℕ) :
    Path R (axis σ) false n (fun i => eigen B V W₀ p J (I i) (π₀ i)) := by
  have hc := (Run.clock s.time n).fst (x := fun _ => (0:ℝ))
  simp only [s.scale] at hc
  apply ((hc.pow 2).mul (s.freq q₀ hv n)).congr
  exact .of_forall fun i => .of_forall fun z => level_eq B _ _ _

lemma op (n : ℕ) :
    Path R (axis σ) false n (fun i => inverseOp B V W₀ p J (I i) (π₀ i)) := by
  have hg := (s.pot q₀ hv n 0).base.green
    (s.freq q₀ hv n) (s.vec q₀ hv n 0).base (s.moving q₀ hv).line
  have hc := (Run.inv_clock s.time n).fst (x := fun _ => (0:ℝ))
  simp only [s.scale] at hc
  apply (hg.smul (hc.pow 2)).congr
  exact .of_forall fun i => .of_forall fun z => by
    dsimp only
    rw [inv_pow]
    rfl

end Sample


end Corner.PulseBox
