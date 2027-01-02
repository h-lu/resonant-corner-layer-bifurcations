module
public import Resonant.Away.Jets

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Up
variable {ι : Type} {R : Regime ι} {n k : ℕ} {b : Bool} {B : Base N}
    {u v w f g : ι → X B} {c : ι → ℝ}


def Represents {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (R : Regime ι) (b : Bool) (L : A →L[ℝ] X B) (u : ι → X B) :=
  ∃ a : ι → A, Cost R b a ∧ (fun i => L (a i)) =ᶠ[R.l] u

section
variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : A →L[ℝ] X B} {M : Y →L[ℝ] X B}

lemma represents_step
    (ih : ∀ u : ι → X B, Jets R b n u ↔ Represents R b L u) :
    Jets R b (n+1) u ↔ Represents (A := ↥(Up.step L)) R b (fstL L) u := by
  constructor
  · rintro ⟨h,p,hp,hq⟩
    choose w hw he using fun j => (ih _).mp (hq j)
    let W : ι → X B × (Fin N → A) := fun i => (u i,fun j => w j i)
    have hc : Cost R b W := h.prod (Cost.pi hw)
    have hm : ∀ᶠ i in R.l, W i ∈ Up.step L := by
      filter_upwards [hp,eventually_all.mpr he] with i hi hi'
      change Grad (u i) (fun j => L (w j i))
      rw [show (fun j => L (w j i)) = fun j => p j i from funext hi']
      exact hi
    let a : ι → Up.step L := fun i => if h : W i ∈ Up.step L then ⟨_,h⟩ else 0
    have ha : (fun i => (a i).val) =ᶠ[R.l] W := hm.mono fun i hi => by simp [a,hi]
    exact ⟨a,hc.congr ha,ha.mono fun _ hi => congrArg Prod.fst hi⟩
  rintro ⟨a,ha,he⟩
  have h0 := (ha.clm (fstL L)).congr he.symm
  have hc := (ha.clm (Up.step L).subtypeL).clm (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨h0,fun j i => L ((a i).val.2 j),?_,fun j => (ih _).mpr ?_⟩
  · filter_upwards [he] with i hi
    rw [← hi]
    exact (a i).property
  exact ⟨_,hc.clm (ContinuousLinearMap.proj j),EventuallyEq.rfl⟩

lemma transfer [CompleteSpace A] [CompleteSpace Y] (h : Models B n L) (h' : Models B n M)
    (hu : Represents R b L u) : Represents R b M u := by
  obtain ⟨T,hT⟩ := closed_lift L M h'.inj
    (fun a => (h'.range _).mp ((h.range _).mpr ⟨a,rfl⟩))
  obtain ⟨a,ha,he⟩ := hu
  exact ⟨_,ha.clm T,he.mono fun i hi => (hT _).trans hi⟩

lemma jet_model [CompleteSpace A] (h : Models B n L) :
    Jets R b n u ↔ Represents R b L u := by
  induction n generalizing A u with
  | zero =>
    obtain ⟨T,hT⟩ := closed_lift (ContinuousLinearMap.id ℝ _) L h.inj
      (fun _ => (h.range _).mp trivial)
    constructor
    · exact fun hu => ⟨_,hu.value.clm T,Eventually.of_forall fun i => hT _⟩
    rintro ⟨w,hw,he⟩
    exact (hw.clm L).congr he.symm
  | succ n ih =>
    obtain ⟨Y,_,_,_,M,hM⟩ := models B n
    rw [represents_step (L := M) (fun _ => ih hM)]
    exact ⟨transfer hM.next h,transfer h hM.next⟩

end

lemma Jets.gain (h : Jets R b n u) :
    Jets R b (n+1) (fun i => S B (u i)) := by
  obtain ⟨A,_,_,_,L,hL⟩ := models B n
  obtain ⟨w,hw,he⟩ := (jet_model hL).mp h
  obtain ⟨T,hT⟩ := closed_lift (B' := ↥(Up.step L)) ((S B).comp L) (fstL L)
    hL.next.inj (fun a => (hL.next.range _).mp (((hL.range _).mpr ⟨a,rfl⟩).S))
  refine (jet_model hL.next).mpr ⟨_,hw.clm T,?_⟩
  filter_upwards [he] with i hi
  exact (hT _).trans (congrArg (S B) hi)

end Corner.Away
