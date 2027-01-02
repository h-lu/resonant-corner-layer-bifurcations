module
public import Resonant.Gauge.Pull

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}
open Whorl
variable {N : ℕ} {P : Pool N} {v : Normal} {R : Whorl.Branches P v}
  {b : ι → Spot P} {D : ι → Set (E N)} {c : Sample.Path N}
  {x y : E N} {S : Set (E N)} {r : ℝ}


def layer (R : Whorl.Branches P v) (S : Set (E N)) (j : ℕ) : Profile N :=
  fun a => R.layer a S j

lemma local_low (R : Whorl.Branches P v) (hS : Label c.base.d S) (hx : x ∈ region c.base.tube)
    (he : c.base.tube.π x ∈ S) (t : ℝ) (j : ℕ) :
    along (layer R S j) c =ᶠ[𝓝 (t,x)] along (R.low j) c := by
  have h := (projected_split c.base.valid hS c.base.tube).yes.eventually_mem ⟨hx,he⟩
  exact ((continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually h).mono
    fun _ hz => ite_eq_left hz.2

lemma local_high (R : Whorl.Branches P v) (hS : Label c.base.d S) (hx : x ∈ region c.base.tube)
    (he : c.base.tube.π x ∉ S) (t : ℝ) (j : ℕ) :
    along (layer R S j) c =ᶠ[𝓝 (t,x)] along (R.high j) c := by
  have h := (projected_split c.base.valid hS c.base.tube).no.eventually_mem ⟨hx,he⟩
  exact ((continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually h).mono
    fun _ hz => ite_eq_right hz.2

lemma layer_joint (R : Whorl.Branches P v) (hS : Label c.base.d S) (j : ℕ) :
    Reg (univ ×ˢ region c.base.tube) (along (layer R S j) c) := by
  rintro ⟨t,x⟩ hz s
  have ht : ContinuousAt Prod.fst ((t,x),s) := continuousAt_fst
  by_cases he : c.base.tube.π x ∈ S
  · exact ((R.lower.bound j).joint c _ hz s).congr_of_eventuallyEq
      ((ht.eventually (local_low R hS hz.2 he t j)).mono fun _ h => congrFun h _)
  exact ((R.upper.bound j).joint c _ hz s).congr_of_eventuallyEq
    ((ht.eventually (local_high R hS hz.2 he t j)).mono fun _ h => congrFun h _)

lemma layer_growth (R : Whorl.Branches P v) (hD : ∀ i, Label (b i).c.base.d (D i))
    (hb : ∀ i, (b i).x ∈ band (b i).c.base.d) (j : ℕ) :
    Growth (fun i => (b i).point) (idx j) (fun i => along (layer R (D i) j) (b i).c) := by
  refine either (expressed (R.lower.bound j) hb) (expressed (R.upper.bound j) hb) ?_
  intro i
  by_cases h : (b i).c.base.tube.π (b i).x ∈ D i
  · exact Or.inl (local_low R (hD i) (in_tube hb i) h _ j)
  exact Or.inr (local_high R (hD i) (in_tube hb i) h _ j)


end Corner.Gauge
