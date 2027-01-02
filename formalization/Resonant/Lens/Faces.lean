module
public import Resonant.Lens.Tail
public import Resonant.Reference.Deficit

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {σ τ : ℝ} {U : Line} {P : Pool N} {D : Set (E N)} {n : ℤ}


def face (v : Normal) (σ : ℝ) (D : Set (E N)) : Profile N :=
  fun a x => if a.tube.π x ∈ D then Whorl.head N (sideTail σ v.lower) a x
    else Whorl.head N (sideTail σ v.upper) a x

variable {c : Sample.Path N} {a : Site N}

lemma face_local (v : Normal) (hD : Label c.base.d D)
    (hx : x ∈ region c.base.tube) (σ t : ℝ) :
    Sample.along (face v σ D) c =ᶠ[𝓝 (t,x)]
      Sample.along (Whorl.head N (sideTail σ
        (if c.base.tube.π x ∈ D then v.lower else v.upper))) c := by
  by_cases he : c.base.tube.π x ∈ D
  · rw [ite_eq_left he]
    have h := (projected_split c.base.valid hD c.base.tube).yes.eventually_mem ⟨hx,he⟩
    exact ((continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually h).mono
      fun _ hz => ite_eq_left hz.2
  rw [ite_eq_right he]
  have h := (projected_split c.base.valid hD c.base.tube).no.eventually_mem ⟨hx,he⟩
  exact ((continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually h).mono
    fun _ hz => ite_eq_right hz.2

lemma face_growth (hv : Calibrated v) (hσ : Side σ) {b : ι → Spot P}
    {D : ι → Set (E N)} (hD : ∀ i, Label (b i).c.base.d (D i))
    (hb : ∀ i, (b i).x ∈ band (b i).c.base.d) (n : ℤ) :
    Growth (fun i => (b i).point) n (fun i => Sample.along (face v σ (D i)) (b i).c) := by
  refine Gauge.either (expressed (tail_expr _ hv hv.lower hσ n) hb)
    (expressed (tail_expr _ hv hv.upper hσ n) hb) fun i => ?_
  have he := face_local v (hD i) (in_tube hb i) σ (b i).t
  split_ifs at he with h
  · exact Or.inl he
  exact Or.inr he

lemma face_joint (P : Pool N) (hv : Calibrated v) (hσ : Side σ) (hD : Label c.base.d D) :
    Reg (univ ×ˢ region c.base.tube) (Sample.along (face v σ D) c) := by
  rintro ⟨t,x⟩ hz s
  have hu : Matched (if c.base.tube.π x ∈ D then v.lower else v.upper) := by
    split_ifs
    · exact hv.lower
    exact hv.upper
  refine ((tail_expr P hv hu hσ 0).joint c _ hz s).congr_of_eventuallyEq ?_
  · exact ((continuousAt_fst : ContinuousAt Prod.fst ((t,x),s)).eventually
      (face_local v hD hz.2 σ t)).mono fun _ h => congrFun h _

lemma face_eq (hv : Calibrated v) (R : Whorl.Branches P v)
    (hD : Label a.d D) (hx : x ∈ region a.tube)
    (hs : -1 ≤ σ*(scale a x*s)) :
    face v σ D a x s = R.layer a D 0 x s - ratio a.tube x * (σ*s) := by
  rw [Inner.lead (R.tube hv a hD),branch,scaled,← scale_cube a.valid hx]
  simp only [face,mem_preimage,Whorl.head,potential,Pi.mul_apply]
  split_ifs <;> simp only [Pi.mul_apply,NormalODE.coeff,stretch] <;>
    rw [sideTail_eq _ hs] <;> unfold scale <;> ring

end Corner.Lens
