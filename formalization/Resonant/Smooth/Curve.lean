module
public import Resonant.Smooth.Graph

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}
variable {z w : X P} {p q : Fin N → X P}
variable {A B' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] {I : Opens ℝ} {t : ℝ} {u v : ℝ → X P}


lemma models (P : Base N) (n : ℕ) :
    ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : CompleteSpace A),
      ∃ L : A →L[ℝ] X P, Models P n L := by
  induction n with
  | zero =>
    refine ⟨X P,inferInstance,inferInstance,inferInstance,ContinuousLinearMap.id ℝ _,
      fun _ _ h => h,fun z => ⟨fun _ => ⟨z,rfl⟩,fun _ => trivial⟩,fun I u => ?_⟩
    constructor
    · exact fun h => ⟨u,h,fun _ _ => rfl⟩
    · rintro ⟨w,hw,he⟩
      exact hw.congr fun _ ht => (he _ ht).symm
  | succ n ih =>
    obtain ⟨A,h₁,h₂,h₃,L,h⟩ := ih
    exact ⟨↥(step L),inferInstance,inferInstance,inferInstance,fstL L,h.next⟩

lemma Curve.S (hu : Curve I P n u) : Curve I P (n+1) (fun t => Folds.S P (u t)) := by
  obtain ⟨A,_,_,_,L,h⟩ := models P n
  obtain ⟨G,hG,he⟩ := (h.curves I u).mp hu
  obtain ⟨T,hT⟩ := closed_lift (B' := ↥(step L)) ((Folds.S P).comp L) (fstL L)
    h.next.inj (fun a => (h.next.range _).mp (((h.range _).mpr ⟨a,rfl⟩).S))
  refine (h.next.curves I _).mpr ⟨fun t => T (G t),smoothPost T hG,fun t ht => ?_⟩
  rw [hT,ContinuousLinearMap.comp_apply,he _ ht]

lemma Curve.reg (hu : Curve I P n u) (ht : t ∈ I) : Regular P n (u t) := by
  obtain ⟨A,_,_,_,L,h⟩ := models P n
  obtain ⟨G,_,he⟩ := (h.curves I u).mp hu
  exact (h.range _).mpr ⟨_,he _ ht⟩

lemma Curve.const (h : Regular P n z) : Curve I P n (fun _ => z) := by
  obtain ⟨A,_,_,_,L,hL⟩ := models P n
  obtain ⟨a,ha⟩ := (hL.range _).mp h
  exact (hL.curves _ _).mpr ⟨fun _ => a,contDiffOn_const,fun _ _ => ha⟩

lemma Curve.congr (hu : Curve I P n u) (he : EqOn v u (I : Set ℝ)) : Curve I P n v := by
  obtain ⟨A,_,_,_,L,h⟩ := models P n
  obtain ⟨G,hG,h₁⟩ := (h.curves I u).mp hu
  exact (h.curves I v).mpr ⟨G,hG,fun _ ht => (h₁ _ ht).trans (he ht).symm⟩

lemma Curve.smooth (hu : Curve I P n u) : ContDiffOn ℝ ∞ u (I : Set ℝ) := by
  cases n with
  | zero => exact hu
  | succ n => rw [Curve] at hu; exact hu.1

lemma Curve.down (hu : Curve I P (n+1) u) : Curve I P n u := by
  induction n generalizing u with
  | zero => exact hu.smooth
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    exact ⟨h,p,hp,fun i => ih (hq i)⟩

lemma Curve.add (hu : Curve I P n u) (hv : Curve I P n v) :
    Curve I P n (fun t => u t + v t) := by
  induction n generalizing u v with
  | zero => exact hu.smooth.add hv.smooth
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    obtain ⟨h',p',hp',hq'⟩ := hv
    exact ⟨h.add h',fun i t => p i t + p' i t,fun t ht => (hp t ht).add (hp' t ht),
      fun i => ih (hq i) (hq' i)⟩

lemma Curve.sub (hu : Curve I P n u) (hv : Curve I P n v) :
    Curve I P n (fun t => u t - v t) := by
  induction n generalizing u v with
  | zero => exact hu.smooth.sub hv.smooth
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    obtain ⟨h',p',hp',hq'⟩ := hv
    exact ⟨h.sub h',fun i t => p i t - p' i t,fun t ht => (hp t ht).sub (hp' t ht),
      fun i => ih (hq i) (hq' i)⟩

lemma Curve.smul {c : ℝ → ℝ} (hu : Curve I P n u) (hc : ContDiffOn ℝ ∞ c (I : Set ℝ)) :
    Curve I P n (fun t => c t • u t) := by
  induction n generalizing u with
  | zero => exact hc.smul hu.smooth
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    exact ⟨hc.smul h,fun i t => c t • p i t,fun t ht => (hp t ht).smul (c t),fun i => ih (hq i)⟩

lemma Curve.mul (hu : Curve I P n u) (hv : Curve I P n v) :
    Curve I P n (fun t => u t * v t) := by
  induction n generalizing u v with
  | zero => exact hu.smooth.mul hv.smooth
  | succ k ih =>
    have h₁ := hu.down
    have h₂ := hv.down
    obtain ⟨h,p,hp,hq⟩ := hu
    obtain ⟨h',p',hp',hq'⟩ := hv
    exact ⟨h.mul h',fun i t => p i t * v t + u t * p' i t,
      fun t ht => (hp t ht).mul (hp' t ht),fun i => (ih (hq i) h₂).add (ih h₁ (hq' i))⟩

end Corner.Up

