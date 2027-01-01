module
public import Resonant.PulseScale.Inverse

@[expose] public noncomputable section
namespace Corner.PulseBatch
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}

abbrev Batch (ι : Type) (N : ℕ) := ι → ℝ → Family N
abbrev Point (N : ℕ) := (ℝ × ℝ) × E N
abbrev Letter (N : ℕ) := Option (Option (Fin N))

variable {f g w z : Batch ι N} {α : Letter N} {e : ι}

def lift (u : Family N) : Batch ι N := fun _ _ => u

def view (f : Batch ι N) (e : ι) (z : Point N) := f e z.1.1 z.1.2 z.2

/-- Letters are motion in the mean, logarithmic scale, and spatial coordinates. -/
def act : Letter N → Batch ι N → Batch ι N
  | none, f => fun e t h x => deriv (fun s => f e s h x) t
  | some o, f => fun e t => actD o (f e t)

def At (K : Set (E N)) (h : ℝ) (f : Batch ι N) :=
  ∀ e t, ∀ x ∈ K, ContDiffAt ℝ ∞ (view f e) ((t,h),x)

def Same (K : Set (E N)) (h : ℝ) (f g : Batch ι N) :=
  ∀ e t, ∀ x ∈ K, view f e =ᶠ[𝓝 ((t,h),x)] view g e

def Ready (K : Set (E N)) (f : Batch ι N) := ∀ᶠ h in 𝓝[>] (0:ℝ), At K h f

def LocalEq (K : Set (E N)) (f g : Batch ι N) := ∀ᶠ h in 𝓝[>] (0:ℝ), Same K h f g

lemma act_eq (he : view f e =ᶠ[𝓝 ((t,h),x)] view g e) (α : Letter N) :
    act α f e t h x = act α g e t h x := by
  cases α with
  | none =>
    have ht : (fun s => f e s h x) =ᶠ[𝓝 t] fun s => g e s h x :=
      he.comp_tendsto ((continuousAt_id.prodMk_nhds continuousAt_const).prodMk_nhds
        continuousAt_const)
    exact ht.deriv_eq
  | some o =>
    have ht : Tendsto (fun z : ℝ × E N => ((t,z.1),z.2)) (𝓝 (h,x)) (𝓝 ((t,h),x)) :=
      (continuousAt_const.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd
    exact act_congr (f := f e t) (g := g e t) (he.comp_tendsto ht) o

lemma Same.act (he : Same K h f g) (α : Letter N) : Same K h (act α f) (act α g) :=
  fun e t x hx => (he e t x hx).eventuallyEq_nhds.mono fun z hz =>
    act_eq (t := z.1.1) (h := z.1.2) (x := z.2) hz α

lemma Same.symm (he : Same K h f g) : Same K h g f := fun _ _ _ hx => (he _ _ _ hx).symm

lemma At.congr (hf : At K h f) (he : Same K h f g) : At K h g :=
  fun _ _ _ hx => (hf _ _ _ hx).congr_of_eventuallyEq (he _ _ _ hx).symm

lemma slice (hf : ContDiffAt ℝ ∞ (view f e) ((t,h),x)) :
    ContDiffAt ℝ ∞ (joint (f e t)) (h,x) :=
  hf.comp (f := fun z : ℝ × E N => ((t,z.1),z.2)) (h,x)
    ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

lemma at_act (hf : ContDiffAt ℝ ∞ (view f e) ((t,h),x)) (α : Letter N) :
    ContDiffAt ℝ ∞ (view (act α f) e) ((t,h),x) := by
  cases α with
  | none =>
    have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : Point N => fun s => f e s z.1.2 z.2))
        (((t,h),x),t) := hf.comp (f := fun z : Point N × ℝ => ((z.2,z.1.1.2),z.1.2))
      (((t,h),x),t) ((contDiffAt_snd.prodMk contDiffAt_fst.fst.snd).prodMk contDiffAt_fst.snd)
    exact (hh.fderiv (g := fun z : Point N => z.1.1) (m := ∞) contDiffAt_fst.fst (by simp)).clm_apply
      contDiffAt_const
  | some o =>
    cases o with
    | none =>
      have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : Point N => fun s => f e z.1.1 s z.2))
          (((t,h),x),h) := hf.comp (f := fun z : Point N × ℝ => ((z.1.1.1,z.2),z.1.2))
        (((t,h),x),h) ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
      exact contDiffAt_fst.snd.mul
        ((hh.fderiv (g := fun z : Point N => z.1.2) (m := ∞) contDiffAt_fst.snd (by simp)).clm_apply
          contDiffAt_const)
    | some i =>
      have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : Point N => f e z.1.1 z.1.2))
          (((t,h),x),x) := hf.comp (f := fun z : Point N × E N => (z.1.1,z.2))
        (((t,h),x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      exact (hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply
        contDiffAt_const

lemma At.act (hf : At K h f) (α : Letter N) : At K h (act α f) :=
  fun _ _ _ hx => at_act (hf _ _ _ hx) α

lemma At.add (hf : At K h f) (hg : At K h g) : At K h (f+g) :=
  fun _ _ _ hx => (hf _ _ _ hx).add (hg _ _ _ hx)

lemma At.mul (hf : At K h f) (hg : At K h g) : At K h (f*g) :=
  fun _ _ _ hx => (hf _ _ _ hx).mul (hg _ _ _ hx)


end Corner.PulseBatch
