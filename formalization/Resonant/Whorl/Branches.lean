module
public import Resonant.Whorl.Series
public import Resonant.PulseBase.Center

@[expose] public noncomputable section
namespace Corner.Whorl
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore NormalODE Sample
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k l : ℕ} {m n : ℤ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Pool N} {a b : Site N} {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {O : Set X} {U : Set Y} {W H : Profile N} {v : Normal}


variable {L M : Sequence N} {V : Line} {D F' : Set (E N)}

lemma Built.inner (h : Built P V L) (hv : Calibrated v) (a : Site N)
    (hs : Split (region a.tube) D)
    (hc : ∀ x, (if x ∈ D then v.lower else v.upper) = V) :
    Inner v a.d (region a.tube) D a.tube.ρ (cubeScale a.tube) (ratio a.tube) (fiber L a) := by
  have he : head N V a = branch v D (cubeScale a.tube) := by
    funext x
    rw [branch,hc]
    rfl
  have h₀ : fiber L a 0 = head N V a := congrFun h.lead a
  refine ⟨fun i => (h.bound i).both a,h₀.trans he,?_,?_,?_⟩
  · rw [h₀,he]
    exact ends hv hs (scale_pos a.valid _) (fun _ hx => scale_cube a.valid hx)
  · rw [h₀,he]
    exact fun _ hx s => lead_equation hv D (scale_cube a.valid hx) s
  intro i x hx
  rw [h₀]
  exact h.step i a hx

structure Branches (P : Pool N) (v : Normal) where
  low : Sequence N
  high : Sequence N
  lower : Built P v.lower low
  upper : Built P v.upper high

lemma branches (P : Pool N) (hv : Calibrated v) : Nonempty (Branches P v) := by
  obtain ⟨L,hL⟩ := build P hv hv.lower hv.no_zero
  obtain ⟨M,hM⟩ := build P hv hv.upper (upper_regular hv)
  exact ⟨L,M,hL,hM⟩

namespace Branches
variable (R : Branches P v)

def layer (a : Site N) (D : Set (E N)) : Coeff N :=
  PulseBase.profile a.tube (fiber R.low a) (fiber R.high a) D

def center (a : Site N) (D : Set (E N)) : Coeff N :=
  central a.tube (R.layer a D)

lemma tube (hv : Calibrated v) (a : Site N) (hD : Label a.d D) :
    Tube v a.d D a.tube (R.layer a D) :=
  PulseBase.pasted a.valid hv hD
    (R.lower.inner hv a ⟨by simpa using region_open a.tube,by simp⟩ (by simp))
    (R.upper.inner hv a ⟨by simp,by simpa using region_open a.tube⟩ (by simp))

lemma local_low (hD : Label a.d D) (hx : x ∈ region a.tube) (he : a.tube.π x ∈ D)
    (i : ℕ) : R.layer a D i =ᶠ[𝓝 x] R.low i a :=
  ((projected_split a.valid hD a.tube).yes.eventually_mem ⟨hx,he⟩).mono
    fun _ hz => ite_eq_left hz.2

lemma local_high (hD : Label a.d D) (hx : x ∈ region a.tube) (he : a.tube.π x ∉ D)
    (i : ℕ) : R.layer a D i =ᶠ[𝓝 x] R.high i a :=
  ((projected_split a.valid hD a.tube).no.eventually_mem ⟨hx,he⟩).mono
    fun _ hz => ite_eq_right hz.2

lemma agree (hD : Label a.d D) (hF : Label b.d F')
    (he : Twin a.d b.d y) (hy : y ∈ D ↔ y ∈ F') (i : ℕ) (s : ℝ) :
    Identical y (fun z => R.layer a D i z s) (fun z => R.layer b F' i z s) := by
  have ha : y ∈ region a.tube := (a.tube.near a.valid he.fst).self_of_nhds
  have hb : y ∈ region b.tube := (b.tube.near b.valid he.snd).self_of_nhds
  have hl : a.tube.π y ∈ D ↔ y ∈ D := by rw [(a.tube.base a.valid he.fst).2]
  have hr : b.tube.π y ∈ F' ↔ y ∈ D := by rw [(b.tube.base b.valid he.snd).2,hy]
  by_cases h : y ∈ D
  · exact fun k => ((R.lower.bound i).agree he s k).change
      (.of_forall fun _ => (R.local_low hD ha (hl.mpr h) i).mono fun _ hh => congrFun hh s)
      ((R.local_low hF hb (hr.mpr h) i).mono fun _ hh => congrFun hh s)
  exact fun k => ((R.upper.bound i).agree he s k).change
    (.of_forall fun _ => (R.local_high hD ha (hl.not.mpr h) i).mono fun _ hh => congrFun hh s)
    ((R.local_high hF hb (hr.not.mpr h) i).mono fun _ hh => congrFun hh s)

lemma locality (hv : Calibrated v) (hD : Label a.d D) (hF : Label b.d F')
    (he : Twin a.d b.d y) (hy : y ∈ D ↔ y ∈ F') (i : ℕ) (s : ℝ) :
    R.center a D i y s = R.center b F' i y s :=
  he.center (R.tube hv a hD) (R.tube hv b hF) (R.agree hD hF he hy) i s

end Branches


end Corner.Whorl
