module
public import Resonant.Smooth.Curve
public import Resonant.Folds.PhysicalArc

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


lemma curve_const (P : Base N) (hf : Smooth P.d.closed f) (n : ℕ) (I : Opens ℝ) :
    Curve I P n (fun _ => restricted P hf) := by
  apply Curve.const
  apply Regular.of_bar
  intro y hy
  refine (AtB.smooth (hf y hy)).congr P.ok.isOpen (Eventually.of_forall fun z hz => ?_)
  exact extn_eq _ (subset_closure hz)

lemma curve_equation (hg : Smooth P.d.closed g) {l : ℝ → ℝ}
    (hl : ContDiffOn ℝ ∞ l (I : Set ℝ)) (hp : ∀ t ∈ I, 0 < l t)
    (hu : ContDiffOn ℝ ∞ u (I : Set ℝ))
    (he : ∀ t ∈ I, eqn (l t) (u t) (restricted P hg) = 0) (n : ℕ) :
    Curve I P n u := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    have hq : Curve I P n (fun _ => gap P + restricted P hg) :=
      (curve_const P P.ok.gap_smooth n I).add (curve_const P hg n I)
    have ha : Curve I P n (fun t => u t - mean P) :=
      ih.sub (curve_const P P.ok.mean_smooth n I)
    have hr : Curve I P n (fun t => rhs (l t) (u t) (restricted P hg)) := by
      simp only [rhs,sq]
      exact ((ih.smul hl).add (hq.mul hq)).sub (ha.mul ha)
    refine (hr.S.smul (hl.inv (fun t ht => (hp t ht).ne'))).congr ?_
    intro t ht
    have h : l t • u t = S P (rhs (l t) (u t) (restricted P hg)) := sub_eq_zero.mp (he t ht)
    simp only [← h,Pi.inv_apply,inv_smul_smul₀ (hp t ht).ne']

lemma curve_arc {a : ℝ} (hg : Smooth P.d.closed g) (c : Arc (restricted P hg) a z w) :
    ∃ I : Opens ℝ, 0 ∈ I ∧ ∀ n, Curve I P n c.state := by
  obtain ⟨s,hs,he⟩ := Metric.mem_nhds_iff.mp c.local_eq
  let I : Opens ℝ := ⟨ball 0 s,isOpen_ball⟩
  refine ⟨I,mem_ball_self hs,curve_equation hg (l := c.lam)
    (fun t ht => (he ht).2.1.contDiffWithinAt) (fun t ht => (he ht).1)
    (fun t ht => (he ht).2.2.1.contDiffWithinAt)
    (fun t ht => (he ht).2.2.2.2.2.2.1)⟩

end Corner.Up

