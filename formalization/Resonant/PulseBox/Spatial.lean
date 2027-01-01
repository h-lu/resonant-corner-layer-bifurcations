module
public import Resonant.PulseBox.Graph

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
variable {w₀ : (ℝ × ℝ) × ℝ}


def graphOpen (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T : ℝ) (i : ℕ) (j : ControlLine) :
    Opens ((ℝ × ℝ) × ℝ) :=
  ⟨{w | w.1 ∈ chartOpen B V W₀ p A₀ J γ K T i j ∧ |w.2| < p.H i ^ T},
    ((chartOpen _ _ _ _ _ _ _ _ _ _ _).isOpen.preimage continuous_fst).inter
      (isOpen_lt continuous_snd.abs continuous_const)⟩

lemma good (h : w₀ ∈ graphOpen B V W₀ p A₀ J γ K T i j₀) :
    (onLine B V W₀ p A₀ J i j₀ w₀.1).valid (p.H i^K) w₀.2 :=
  (PulseWindow.valid h.1).2.2.good _ h.2.le

lemma force (h : w₀ ∈ graphOpen B V W₀ p A₀ J γ K T i j₀) :
    Forced (physicalPot B V W₀ p i j₀ w₀.1) (whole B V W₀ p A₀ J K i j₀ w₀)
      (((momentH (p.H i) w₀.1)^2)⁻¹ •
        (answer B V W₀ p A₀ J K i j₀ w₀ • PulseTrack.wave B V W₀ p J i j₀ w₀.1 -
          (physicalErr B p A₀ i j₀ w₀.1 + whole B V W₀ p A₀ J K i j₀ w₀ ^ 2))) := by
  have hf := (PulseWindow.valid h.1).2.1
  have hm := at_frame hf.margin hf.unit
  have hr := hf.margin.reg
  have hh := hm.projected hr.potential (solves_graph (good h))
  unfold physicalPot
  change Forced (potential B (coeff V W₀ i j₀ w₀.1) (momentH (p.H i) w₀.1)) _ _
  rw [hr.potential,acts_iff hr.pos,smul_inv_smul₀ (pow_ne_zero _ hr.pos.ne')]
  exact hh

namespace Sample
variable (s : Sample R B V W₀ p A₀ J γ K T I π₀ σ) (hv : Calibrated v)
  (hx : ∀ᶠ i in R.l, |X₀ i| < p.H (I i) ^ T)
include s hx

lemma entry : ∀ᶠ i in R.l, amps σ X₀ i ∈ graphOpen B V W₀ p A₀ J γ K T (I i) (π₀ i) :=
  (s.ready.and hx).mono fun _ h => ⟨h.1.entry,h.2⟩

include q₀ hv
theorem spatial (n k : ℕ) :
    Fields R (amps σ X₀) false n k (fun i => whole B V W₀ p A₀ J K (I i) (π₀ i)) := by
  induction k with
  | zero => exact (s.profile q₀ hv hx n).spatial
  | succ k ih =>
    have hp := (s.pot q₀ hv n k).fst (x := X₀)
    have he := (s.err q₀ hv n k).fst (x := X₀)
    have hg := ((s.vec q₀ hv n k).fst.smul (s.response q₀ hv hx n)).sub (he.add ih.sqField)
    have hi := (((Run.inv_clock s.time n).pow 2).fst (x := fun _ => (0:ℝ))).fst (x := X₀)
    simp only [s.scale,inv_pow] at hi
    have hv := (((field_one B R (amps σ X₀) n k).sub hp).timesField ih).add (hg.smul hi)
    apply hv.gain.congr
    filter_upwards [s.entry hx] with i ht
    filter_upwards [(graphOpen _ _ _ _ _ _ _ _ _ _ _).isOpen.eventually_mem ht] with y hy
    exact (force hy).symm

theorem correct (n k : ℕ) :
    Fields R (amps σ X₀) false n k (fun i => remainder B V W₀ p A₀ J K (I i) (π₀ i)) :=
  (s.spatial q₀ hv hx n k).sub ((s.vec q₀ hv n k).fst.smul (s.amp_path hx n))

end Sample


end Corner.PulseBox
