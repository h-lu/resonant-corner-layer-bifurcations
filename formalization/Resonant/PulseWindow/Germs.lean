module
public import Resonant.PulseTrack.Parameters

@[expose] public noncomputable section
namespace Corner.PulseWindow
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


/- At each index take a neighbourhood of its own parameter point.
No uniform radius over the index set is required. -/
variable {M : Type} [TopologicalSpace M] {y : ι → M}
  {A : Type} [NormedAddCommGroup A] {f : ι → M → A} {c₀ : Bool}

def germs (R : Regime ι) (y : ι → M) : Filter (ι × M) :=
  R.l.bind fun i => Filter.map (fun t => (i,t)) (𝓝 (y i))

lemma germ_iff {P : ι × M → Prop} :
    (∀ᶠ x in germs R y, P x) ↔ ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (y i), P (i,t) := by
  simp only [germs,eventually_bind,eventually_map]

lemma germ_fst (R : Regime ι) (y : ι → M) :
    Tendsto Prod.fst (germs R y) R.l := by
  apply tendsto_def.mpr
  intro S hS
  exact germ_iff.mpr ((eventually_mem_set.mpr hS).mono fun _ hi => .of_forall fun _ => hi)

def expand (R : Regime ι) (y : ι → M) : Regime (ι × M) :=
  ⟨germs R y,fun t => R.h t.1,R.down.comp (germ_fst R y)⟩

lemma expand_iff {P : ι × M → Prop} :
    (∀ᶠ x in (expand R y).l, P x) ↔ ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (y i), P (i,t) := germ_iff

lemma cost_germ (hv : ∀ᶠ i in R.l, ContinuousAt (f i) (y i))
    (hc : Cost R c₀ (fun i => f i (y i))) :
    Cost (expand R y) c₀ (fun x => f x.1 x.2) := by
  cases c₀ with
  | true =>
    intro K
    apply expand_iff.mpr
    filter_upwards [Isolate.small hc K zero_lt_one,hv] with i hi hs
    rw [one_mul] at hi
    exact hs.norm.eventually (Iic_mem_nhds hi)
  | false =>
    obtain ⟨c,hc,k,hk⟩ := (show Variation.Growth _ _ _ from hc)
    refine ⟨2*c,by positivity,k,expand_iff.mpr ?_⟩
    filter_upwards [hk,hv,R.pos] with i hi hs hp
    have ht : ‖f i (y i)‖ < 2*c * R.h i ^ k :=
      hi.2.trans_lt (mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hp _))
    exact (hs.norm.eventually (Iic_mem_nhds ht)).mono fun _ h => ⟨norm_nonneg _,h⟩

lemma path_germ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace ℝ A] {u : ι → Y} {g : ι → Y → A} (hg : Path R u c₀ n g) :
    Cost (expand R u) c₀ (fun x => g x.1 x.2) :=
  cost_germ (hg.reg.mono fun _ h => h.continuousAt) hg.val


end Corner.PulseWindow
