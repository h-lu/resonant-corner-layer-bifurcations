module
public import Resonant.PulseTrack.Open
public import Resonant.PulseTrack.Variation

@[expose] public noncomputable section
namespace Corner.PulseTrack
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


def inverseOp (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (J : ℕ → ℕ) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  RankOne.right (momentH (p.H i) z) (physicalPot B V W₀ p i j z)
    (eigen B V W₀ p J i j z) (wave B V W₀ p J i j z)

def mass (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (J : ℕ → ℕ) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  Isolate.moment (wave B V W₀ p J i j z)

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (π₀ : ι → ControlLine) (ht : Cost R true σ)
include q₀ hv hI hH ht

lemma moving :
    Varying R (fun i => (σ i,(0:ℝ))) (fun i => physicalPot B V W₀ p (I i) (π₀ i))
      (fun i => freq B V W₀ p J (I i) (π₀ i)) (fun i => wave B V W₀ p J (I i) (π₀ i))
      (fun i => radius (momentH (p.H (I i)) (σ i,0)) (p.H (I i)^p.L)) := by
  have hg := near_frame q₀ hv hI hH π₀ ht
  have hm := ((eventual_band q₀.baseline.ref.1 hH (flat_zero ht)).and hg).mono fun i hi =>
    smooth q₀ hi.1.1 (π₀ i) hi.1.2 hi.2
  refine ⟨line q₀ hv hI hH π₀ ht,?_,hm.mono fun _ h => h.1,hm.mono fun _ h => h.2,
    stable q₀ hv hI hH π₀ ht⟩
  filter_upwards [hg] with i hi
  exact hi.mono fun _ hx => ⟨_,at_margin hx.margin hx.unit.fixed hx.unit.norm⟩

lemma vec (n k : ℕ) :
    Fields R (fun i => (σ i,(0:ℝ))) false n k (fun i => wave B V W₀ p J (I i) (π₀ i)) :=
  (moving q₀ hv hI hH π₀ ht).spatial (potential_fields q₀ hv hI hH (flat_zero ht) π₀ n) k

lemma reduced_path (n : ℕ) :
    Path R (fun i => (σ i,(0:ℝ))) false n (fun i => freq B V W₀ p J (I i) (π₀ i)) :=
  ((moving q₀ hv hI hH π₀ ht).jets (potential_fields q₀ hv hI hH (flat_zero ht) π₀ n 0).base).1

lemma eigen_path (n : ℕ) :
    Path R (fun i => (σ i,(0:ℝ))) false n (fun i => eigen B V W₀ p J (I i) (π₀ i)) := by
  have hc := (Run.clock (flat_zero ht) n).fst (x := fun _ => (0:ℝ))
  simp only [hH] at hc
  apply ((hc.pow 2).mul (reduced_path q₀ hv hI hH π₀ ht n)).congr
  exact .of_forall fun i => .of_forall fun z => level_eq B _ _ _

lemma op_path (n : ℕ) :
    Path R (fun i => (σ i,(0:ℝ))) false n (fun i => inverseOp B V W₀ p J (I i) (π₀ i)) := by
  have hg := (potential_fields q₀ hv hI hH (flat_zero ht) π₀ n 0).base.green
    (reduced_path q₀ hv hI hH π₀ ht n) (vec q₀ hv hI hH π₀ ht n 0).base (line q₀ hv hI hH π₀ ht)
  have hc := (Run.inv_clock (flat_zero ht) n).fst (x := fun _ => (0:ℝ))
  simp only [hH] at hc
  apply (hg.smul (hc.pow 2)).congr
  exact .of_forall fun i => .of_forall fun z => by
    dsimp only
    rw [inv_pow]
    rfl

lemma mass_path (n : ℕ) :
    Path R (fun i => (σ i,(0:ℝ))) false n (fun i => mass B V W₀ p J (I i) (π₀ i)) :=
  let he := (vec q₀ hv hI hH π₀ ht n 0).base
  he.pairing (he.mul he)

lemma inverse_mass :
    Cost R false (fun i => (mass B V W₀ p J (I i) (π₀ i) (σ i,0))⁻¹) := by
  apply Cost.of_le ((inv_power R γ).mul_left (Cost.const _ (2:ℝ)))
  filter_upwards [near_frame q₀ hv hI hH π₀ ht] with i hi
  rw [hH]
  have he : 0 < p.H (I i) ^ γ := hi.self_of_nhds.pos
  have hh : p.H (I i) ^ γ / 2 < mass B V W₀ p J (I i) (π₀ i) (σ i,0) := hi.self_of_nhds.lower
  rw [Real.norm_of_nonneg (inv_pos.mpr ((half_pos he).trans hh)).le]
  refine (one_div _).symm.le.trans ((one_div_le_one_div_of_le (half_pos he) hh.le).trans ?_)
  exact (show 1 / (p.H (I i) ^ γ / 2) = 2 * (p.H (I i) ^ γ)⁻¹ by field_simp).le.trans
    (le_abs_self _)


end Corner.PulseTrack
