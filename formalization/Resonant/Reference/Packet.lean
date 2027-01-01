module
public import Resonant.Reference.PulseSolve
public import Resonant.Reference.Sample

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}

def wave (p : Field N) (V : Line) := fun x t => p x * V t

def Germ (K : Set (E N)) (U V : E N → Line) := ∀ x ∈ K, U =ᶠ[𝓝 x] V

lemma Germ.refl (K : Set (E N)) (Y : E N → Line) : Germ K Y Y :=
  fun _ _ => EventuallyEq.rfl

lemma Germ.symm (h : Germ K Y Z) : Germ K Z Y := fun _ hx => (h _ hx).symm
lemma Germ.trans (h : Germ K Y Z) (g : Germ K Z U) : Germ K Y U :=
  fun _ hx => (h _ hx).trans (g _ hx)
lemma Germ.add (h : Germ K Y Z) (g : Germ K U V) : Germ K (Y+U) (Z+V) :=
  fun _ hx => (h _ hx).add (g _ hx)
lemma Germ.mul (h : Germ K Y Z) (g : Germ K U V) : Germ K (Y*U) (Z*V) :=
  fun _ hx => (h _ hx).mul (g _ hx)

lemma Germ.dir (h : Germ K Y Z) (e : E N) : Germ K (pd Y e) (pd Z e) := by
  intro x hx
  filter_upwards [(h x hx).eventuallyEq_nhds] with y hy
  ext t
  have he : (fun z => Y z t) =ᶠ[𝓝 y] fun z => Z z t := hy.mono fun _ hz => congrFun hz _
  exact DFunLike.congr_fun he.fderiv_eq e

lemma Germ.line (h : Germ K Y Z) (j : ℕ) : Germ K (rd Y j) (rd Z j) :=
  fun _ hx => (h _ hx).mono fun _ hy => congrArg (iteratedDeriv j) hy

/-- Finite sums of scalar half-line modes with smooth coefficients.
The germ clause allows differentiation without a uniform open C∞ extension. -/
inductive Packet (K : Set (E N)) : (E N → Line) → Prop
  | wave {p : Field N} {V : Line} : Smooth K p → Modes V → Packet K (RefBuild.wave p V)
  | add {Y Z : E N → Line} : Packet K Y → Packet K Z → Packet K (Y+Z)
  | congr {Y Z : E N → Line} : Packet K Y → Germ K Y Z → Packet K Z

lemma Packet.fixed (hp : Smooth K p) : Packet K (coeff p) := by
  convert Packet.wave hp Modes.one using 1
  ext
  simp [coeff,RefBuild.wave]

lemma Packet.zero (K : Set (E N)) : Packet K 0 :=
  Packet.fixed (p := 0) (fun _ _ => contDiffAt_const)

lemma Packet.reg (h : Packet K Y) : Reg K Y := by
  induction h with
  | wave hp hv =>
    exact fun x hx t => ((hp _ hx).comp (f := Prod.fst) (x,t) contDiffAt_fst).mul
      (hv.reg.contDiffAt.comp (f := Prod.snd) (x,t) contDiffAt_snd)
  | add _ _ hi hj => exact hi.add hj
  | congr _ he hi =>
    intro x hx t
    exact (hi _ hx t).congr_of_eventuallyEq
      (((continuousAt_fst : ContinuousAt Prod.fst (x,t)).eventually (he _ hx)).mono fun z hz => congrFun hz.symm _)

lemma Packet.near_reg (h : Packet K Y) (hx : x ∈ K) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ t, ContDiffAt ℝ k (Function.uncurry Y) (y,t) := by
  induction h with
  | wave hp hv =>
    filter_upwards [((hp _ hx).of_le (by simp : (k:ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy t
    exact (hy.comp (f := Prod.fst) (y,t) contDiffAt_fst).mul
      ((hv.reg.of_le (by simp : (k:ℕ∞ω) ≤ ∞)).contDiffAt.comp (f := Prod.snd) (y,t)
        contDiffAt_snd)
  | add _ _ hi hj =>
    filter_upwards [hi,hj] with y hy hz t using (hy t).add (hz t)
  | congr _ he hi =>
    filter_upwards [hi,(he _ hx).eventuallyEq_nhds] with y hy hz t
    exact (hy t).congr_of_eventuallyEq
      (((continuousAt_fst : ContinuousAt Prod.fst (y,t)).eventually hz).mono fun z h => congrFun h.symm _)

lemma Packet.wave_mul (h : Packet K Y) (hp : Smooth K p) (hv : Modes A) :
    Packet K (RefBuild.wave p A * Y) := by
  induction h with
  | @wave q B hq hu =>
    rw [show RefBuild.wave p A * RefBuild.wave q B =
        RefBuild.wave (p*q) (A*B) by ext; simp [RefBuild.wave]; ring]
    exact Packet.wave (fun _ hx => (hp _ hx).mul (hq _ hx)) (hv.mul hu)
  | add _ _ hi hj => rw [mul_add]; exact hi.add hj
  | congr _ he hi => exact hi.congr ((Germ.refl K _).mul he)

lemma Packet.mul (hu : Packet K U) (hv : Packet K V) : Packet K (U*V) := by
  induction hu with
  | wave hp hf => exact hv.wave_mul hp hf
  | add _ _ hi hj => rw [add_mul]; exact hi.add hj
  | congr _ he hi => exact hi.congr (he.mul (Germ.refl K _))

lemma Packet.sub (hu : Packet K U) (hv : Packet K V) : Packet K (U-V) := by
  rw [sub_eq_add_neg,← neg_one_mul]
  exact hu.add ((Packet.fixed (p := fun _ => -1) (fun _ _ => contDiffAt_const)).mul hv)

lemma Packet.sum {ι : Type} {I : Finset ι} {F : ι → E N → Line}
    (hf : ∀ i ∈ I, Packet K (F i)) : Packet K (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Packet.zero _
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Corner.RefBuild
