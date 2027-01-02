module
public import Resonant.TimeJet.Tensor
public import Resonant.PulseFlow.Forcing

@[expose] public noncomputable section
namespace Corner.TimeJet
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
variable {l : ℕ} {Φ₀ : ι → ℝ → Family N} {F₀ : ℝ → Family N}

def sectionField (F : ℝ → Family N) (l : ℕ) (t a : ℝ) :=
  sectionJet (Function.uncurry (F a)) l t

abbrev continuousJet (B : Base N) (F : ℝ → Family N) (l : ℕ) (t a : ℝ) :=
  iteratedDeriv l (sectionAt B (F a)) t

lemma section_real (h : JointAt B F t) (l : ℕ) :
    Realizes B (sectionJet (Function.uncurry F) l t) (iteratedDeriv l (sectionAt B F) t) := by
  intro x
  exact (along (F := Function.uncurry F) (γ := fun u => (u,x.val)) (t := t)
    (fun u => (hasDerivAt_id' u).prodMk (hasDerivAt_const _ _))
    ((h x x.2).of_le (show (l:ℕ∞ω) ≤ ∞ by simp))).trans (h.eval l x)

lemma var_real (hs : ∀ᶠ a in 𝓝 (0:ℝ), JointAt B (F₀ a) t)
    (hf : FieldVariation B.d B.d.closed (sectionField F₀ l t) φ)
    (hd : DifferentiableAt ℝ (continuousJet B F₀ l t) 0) :
    Realizes B φ (deriv (continuousJet B F₀ l t) 0) := by
  intro x
  have h := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  exact (hf.2.1.1 _ x.2).unique (h.congr_of_eventuallyEq
    (hs.mono fun _ hi => section_real hi l x))

def Admits (B : Base N) (R : Regime ι) (P : ℝ) (F : ι → ℝ → Family N) (l : ℕ) :=
  ∀ᶠ z in (strip R P l).l, ∃ φ,
    FieldVariation B.d B.d.closed (sectionField (F z.1) l z.2) φ

lemma poly_spatial {Φ : ι × ℝ → Field N}
    (hs : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ times R pwr i, JointAt B (Φ₀ i a) t)
    (hf : ∀ᶠ z in (strip R pwr l).l,
      FieldVariation B.d B.d.closed (sectionField (Φ₀ z.1) l z.2) (Φ z))
    (hb : ∀ j, ∃ C > (0:ℝ), ∀ᶠ i in R.l,
      FirstJet (times R pwr i ×ˢ B.d.closed) (fun a => Function.uncurry (Φ₀ i a))
        j (C*R.h i^(-C))) (k : ℕ) :
    Spatial (strip R pwr l) false B.d k Φ := by
  obtain ⟨C,hC,h⟩ := hb (l+k)
  refine ⟨fun z => C*R.h z.1^(-C),Variation.Growth.power (strip R pwr l).scale hC _,
    over_iff.mpr ?_⟩
  filter_upwards [h,hs,over_iff.mp hf] with i hi hs hf t ht x hx
  exact variation_bound (l := l) (t := t)
    (hs.mono fun _ ha => ha t (keep_mem ht) x hx) hi ⟨keep_mem ht,hx⟩
    ((hf _ ht).2.2.2.1 k |>.1 x hx)



abbrev modes (f : ι → RealPath N) (i : ι) (a : ℝ) := ((f i).graph a).ψ

lemma rapid_spatial (s₀ : Paths B R L γ T pwr f₀) (hd : Admits B R pwr (modes f₀) l)
    (h₀ : Cost (during R pwr) true (fun z => deriv (PulseFlow.direction B f₀ z) 0))
    (k : ℕ) (K : ℝ) :
    ∀ᶠ z in (strip R pwr l).l, ∃ w,
      FieldVariation B.d B.d.closed (sectionField (modes f₀ z.1) l z.2) w ∧
        ∀ x ∈ B.d.closed, ‖iteratedFDeriv ℝ k w x‖ ≤ R.h z.1^K := by
  have hs : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ times R pwr i, JointAt B (modes f₀ i a) t :=
    s₀.slices.mono fun _ hi => hi.mono fun _ ha _ ht => (ha _ ht).vector_joint
  obtain ⟨Φ,hf⟩ := select_eventually hd
  have hb : ∀ j, Spatial (strip R pwr l) false B.d j Φ := by
    refine poly_spatial hs hf ?_
    intro j
    obtain ⟨C,hC,hj⟩ := s₀.bounds j
    exact ⟨C,hC,hj.mono fun _ hi => hi.2.2.2.1⟩
  let e := fun z : ι × ℝ => deriv (continuousJet B (modes f₀ z.1) l z.2) 0
  have hr : ∀ᶠ z in (strip R pwr l).l, Realizes B (Φ z) (e z) := by
    have hd := (smaller R pwr l).eventually ((s₀.vector l).each l le_rfl).diff
    refine over_iff.mpr ?_
    filter_upwards [hs,over_iff.mp hf,over_iff.mp hd] with i hi hv ht t h
    exact var_real (hi.mono fun _ ha => ha t (keep_mem h)) (hv t h) (ht t h).differentiableAt
  have he : Cost (strip R pwr l) true e := rapid s₀.vector h₀ l
  have ht : FlatOnSet (strip R pwr l) (fun _ => B.d.closed) Φ := by
    intro P
    filter_upwards [he P,hr] with i hi h x hx
    rw [h ⟨x,hx⟩]
    exact ((e i).norm_coe_le_norm _).trans hi
  have hsm := hf.mono fun _ hi => hi.1
  obtain ⟨A,ha,hA⟩ := (interpolate hsm hr ht hb k).spatial hsm hr
  filter_upwards [hf,ha K,hA] with i hi he hu
  exact ⟨_,hi,fun x hx => (hu _ hx).trans he⟩


end Corner.TimeJet
