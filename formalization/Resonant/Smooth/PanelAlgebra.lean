module
public import Resonant.Smooth.Panel

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
open Corner Folds Nonlinear
set_option autoImplicit false
set_option maxHeartbeats 360000
variable {N n : ℕ} {P : Base N} {x a e : E N}
variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {I : Opens Y} {t : Y} {u v : Y → X P} {L : A →L[ℝ] X P}

lemma Panel.S (hu : Panel I P n u) : Panel I P (n+1) (fun t => Folds.S P (u t)) := by
  obtain ⟨A,_,_,_,L,h,hc⟩ := charts Y P n
  obtain ⟨G,hG,he⟩ := (hc I u).mp hu
  obtain ⟨T,hT⟩ := closed_lift (B' := ↥(step L)) ((Folds.S P).comp L) (fstL L)
    h.next.inj (fun a => (h.next.range _).mp (((h.range _).mpr ⟨a,rfl⟩).S))
  refine (hc.next I _).mpr ⟨fun t => T (G t),panelPost T hG,fun t ht => ?_⟩
  rw [hT,ContinuousLinearMap.comp_apply,he _ ht]

lemma Panel.reg (hu : Panel I P n u) (ht : t ∈ I) : Regular P n (u t) := by
  obtain ⟨A,_,_,_,L,h,hc⟩ := charts Y P n
  obtain ⟨G,_,he⟩ := (hc I u).mp hu
  exact (h.range _).mpr ⟨_,he _ ht⟩

lemma Panel.const {z : X P} (h : Regular P n z) : Panel I P n (fun _ => z) := by
  obtain ⟨A,_,_,_,L,hL,hc⟩ := charts Y P n
  obtain ⟨a,ha⟩ := (hL.range _).mp h
  exact (hc _ _).mpr ⟨fun _ => a,contDiffOn_const,fun _ _ => ha⟩

lemma Panel.congr (hu : Panel I P n u) (he : EqOn v u (I : Set Y)) : Panel I P n v := by
  obtain ⟨A,_,_,_,L,h,hc⟩ := charts Y P n
  obtain ⟨G,hG,h₁⟩ := (hc I u).mp hu
  exact (hc I v).mpr ⟨G,hG,fun _ ht => (h₁ _ ht).trans (he ht).symm⟩

section
omit [FiniteDimensional ℝ Y]
lemma Panel.smooth (hu : Panel I P n u) : ContDiffOn ℝ ∞ u (I : Set Y) := by
  cases n with
  | zero => exact hu
  | succ n => rw [Panel] at hu; exact hu.1

lemma Panel.down (hu : Panel I P (n+1) u) : Panel I P n u := by
  induction n generalizing u with
  | zero => exact hu.smooth
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    exact ⟨h,p,hp,fun i => ih (hq i)⟩

lemma Panel.add (hu : Panel I P n u) (hv : Panel I P n v) :
    Panel I P n (fun t => u t + v t) := by
  induction n generalizing u v with
  | zero => exact hu.smooth.add hv.smooth
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    obtain ⟨h',p',hp',hq'⟩ := hv
    exact ⟨h.add h',fun i t => p i t + p' i t,fun t ht => (hp t ht).add (hp' t ht),
      fun i => ih (hq i) (hq' i)⟩

lemma Panel.sub (hu : Panel I P n u) (hv : Panel I P n v) :
    Panel I P n (fun t => u t - v t) := by
  induction n generalizing u v with
  | zero => exact hu.smooth.sub hv.smooth
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    obtain ⟨h',p',hp',hq'⟩ := hv
    exact ⟨h.sub h',fun i t => p i t - p' i t,fun t ht => (hp t ht).sub (hp' t ht),
      fun i => ih (hq i) (hq' i)⟩

lemma Panel.smul {c : Y → ℝ} (hu : Panel I P n u) (hc : ContDiffOn ℝ ∞ c (I : Set Y)) :
    Panel I P n (fun t => c t • u t) := by
  induction n generalizing u with
  | zero => exact hc.smul hu.smooth
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    exact ⟨hc.smul h,fun i t => c t • p i t,fun t ht => (hp t ht).smul (c t),fun i => ih (hq i)⟩

lemma Panel.mul (hu : Panel I P n u) (hv : Panel I P n v) :
    Panel I P n (fun t => u t * v t) := by
  induction n generalizing u v with
  | zero => exact hu.smooth.mul hv.smooth
  | succ k ih =>
    have h₁ := hu.down
    have h₂ := hv.down
    obtain ⟨h,p,hp,hq⟩ := hu
    obtain ⟨h',p',hp',hq'⟩ := hv
    exact ⟨h.mul h',fun i t => p i t * v t + u t * p' i t,
      fun t ht => (hp t ht).mul (hp' t ht),fun i => (ih (hq i) h₂).add (ih h₁ (hq' i))⟩


end

lemma Panel.derivative (hu : Panel I P n u) (a : Y) :
    Panel I P n (fun t => fderiv ℝ u t a) := by
  obtain ⟨A,_,_,_,L,_,hc⟩ := charts Y P n
  obtain ⟨w,hw,he⟩ := (hc I _).mp hu
  have h := (contDiffOn_succ_iff_fderiv_of_isOpen (n := ∞) I.isOpen).mp
    (show ContDiffOn ℝ (∞+1) w (I : Set Y) by simpa)
  refine (hc I _).mpr ⟨fun t => fderiv ℝ w t a,contDiffOn_clm_apply.mp h.2.2 a,fun t ht => ?_⟩
  have hh := L.hasFDerivAt.comp t (h.1.differentiableAt (I.isOpen.mem_nhds ht)).hasFDerivAt
  exact (congrArg (fun T : Y →L[ℝ] X P => T a) (hh.congr_of_eventuallyEq
    (EqOn.eventuallyEq_of_mem (show EqOn u (L ∘ w) (I : Set Y) from fun s hs => (he s hs).symm)
    (I.isOpen.mem_nhds ht))).fderiv).symm

lemma Curve.pullPanel {J : Opens ℝ} {f : ℝ → X P} (hf : Curve J P n f)
    {g : Y → ℝ} (hg : ContDiffOn ℝ ∞ g (I : Set Y)) (hm : MapsTo g (I : Set Y) J) :
    Panel I P n (fun t => f (g t)) := by
  obtain ⟨A,_,_,_,L,h,hc⟩ := charts Y P n
  obtain ⟨w,hw,he⟩ := (h.curves J _).mp hf
  exact (hc I _).mpr ⟨w ∘ g,hw.comp hg hm,fun _ ht => he _ (hm ht)⟩

end Corner.Up
