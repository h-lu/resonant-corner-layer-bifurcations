module
public import Resonant.PulseCoeff.Select
public import Resonant.ParamTrace.Product

@[expose] public noncomputable section
namespace Corner.PulseCoeff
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

abbrev levelTime {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (U : ℝ × ℝ → Z) (m l : ℕ) (t : ℝ) :=
  iteratedDeriv m (fun a => ParamTrace.time U l (t,a)) 0

def read (E₀ : ℝ × ℝ → Field N) (m l : ℕ) (t : ℝ) (x : E N) :=
  levelTime (fun z => E₀ z x) m l t

lemma read_smooth (he : Lift B O E₀ Z₀) (ht : (t,(0:ℝ)) ∈ O) (m l : ℕ) :
    Smooth B.d.closed (read E₀ m l t) := by
  intro x hx
  let Q := fun a (z : ℝ × E N) => E₀ (z.1,a) z.2
  have h' := (he (t,0) ht).2 x hx
  have hq :=
    h'.comp (f := fun z : ℝ × ℝ × E N => ((z.2.1,z.1),z.2.2)) ((0:ℝ),t,x)
      ((contDiffAt_snd.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.snd)
  exact FirstTrace.section_inf (FirstTrace.regular_line (W := Q) hq l) m

lemma read_real (he : Lift B O E₀ Z₀) (ht : (t,(0:ℝ)) ∈ O) (m l : ℕ) :
    Realizes B (read E₀ m l t) (levelTime Z₀ m l t) := by
  intro x
  let L : X B →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hs := he.smooth.contDiffAt (O.isOpen.mem_nhds ht)
  have hg := (smooth_time l hs).comp (f := fun a => (t,a)) (0:ℝ)
    (contDiffAt_const.prodMk contDiffAt_id)
  refine Eq.trans ?_ (LogBounds.post_linear L hg m)
  apply EventuallyEq.iteratedDeriv_eq
  have hc : ContinuousAt (fun a => (t,a)) (0:ℝ) := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually (O.isOpen.eventually_mem ht)] with a ha
  have h₁ := (he.smooth.contDiffAt (O.isOpen.mem_nhds ha)).comp (f := fun s => (s,a))
    t (contDiffAt_id.prodMk contDiffAt_const)
  refine Eq.trans ?_ (LogBounds.post_linear L h₁ l)
  apply EventuallyEq.iteratedDeriv_eq
  have hd : ContinuousAt (fun s => (s,a)) t := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hd.eventually (O.isOpen.eventually_mem ha)] with s hs
  exact (he _ hs).1 x

def region (r : ℝ) : Opens (ℝ × ℝ) :=
  ⟨{z | timeH r z.1 ∈ Ioo (r/2) (2*r)},
    isOpen_Ioo.preimage ((time_smooth r).continuous.comp continuous_fst)⟩

def clocked (C : Controls → Family N) (r : ℝ) (j : ControlLine) (z : ℝ × ℝ) :=
  C (alongControl j z.2) (timeH r z.1)

def heldVec (B : Base N) (C : Controls → Family N) (r : ℝ) (j : ControlLine) (z : ℝ × ℝ) :=
  Away.trace B (clocked C r j z)

lemma lift_vec (h : Window B.d C i r) (j : ControlLine) :
    Lift B (region r) (clocked C r j) (heldVec B C r j) := by
  intro z hz
  have hj (x) (hx : x ∈ B.d.closed) :
      ContDiffAt ℝ ∞ (Function.uncurry (clocked C r j)) (z,x) :=
    (h.joint _ (Ioo_subset_Icc_self hz) x hx j z.2).comp
      (f := fun u : (ℝ × ℝ) × E N => (u.1.2,timeH r u.1.1,u.2)) (z,x)
      (contDiffAt_fst.snd.prodMk (((time_smooth r).contDiffAt.comp _
        contDiffAt_fst.fst).prodMk contDiffAt_snd))
  exact ⟨trace_eq B (fun x hx => (hj _ hx).comp (f := fun y => (z,y)) x
    (contDiffAt_const.prodMk contDiffAt_id)),hj⟩

lemma read_part (C : Controls → Family N) (r : ℝ) (j : ControlLine) (m l : ℕ) (t : ℝ) :
    read (clocked C r j) m l t = part C m l j (timeH r t) := by
  funext x
  exact congrArg (fun g : Line => iteratedDeriv m g 0) (funext fun a =>
    LogBounds.rebase (fun h => C (alongControl j a) h x) r t l)


end Corner.PulseCoeff
