module
public import Resonant.Smooth.Joint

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


lemma succ_on {s : Set A} {f : A → ℝ} {G : A → A →L[ℝ] ℝ}
    (hd : ∀ y ∈ s, HasFDerivWithinAt f (G y) s y)
    (hG : ContDiffOn ℝ n G s) : ContDiffOn ℝ (n+1:ℕ) f s := by
  rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  exact fun x hx => ⟨s,by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,by simp,G,hd,hG⟩

lemma up_to_closure {s : Set A} {f : A → ℝ} {G : A → A →L[ℝ] ℝ}
    (ho : IsOpen s) (hs : Convex ℝ s) (hc : ContinuousOn f (closure s))
    (hd : ∀ y ∈ s, HasFDerivAt f (G y) y) (hG : ContinuousOn G (closure s)) :
    ∀ y ∈ closure s, HasFDerivWithinAt f (G y) (closure s) y := by
  intro y hy
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hs ho
    (fun z hz => (hc z hz).mono subset_closure)
    (((hG y hy).mono subset_closure).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun _ h => (hd _ h).fderiv.symm))

variable [FiniteDimensional ℝ A] {U : Set A} {G : A → ℝ × E N}

lemma compose_curve (ho : IsOpen U) (hs : Convex ℝ U)
    (hG : ∀ y ∈ closure U, ContDiffAt ℝ ∞ G y)
    (hm : MapsTo G U ((I : Set ℝ) ×ˢ P.d.Ω))
    (hb : MapsTo G (closure U) ((I : Set ℝ) ×ˢ P.d.closed))
    (hu : Curve I P n u) : ContDiffOn ℝ n (joint u ∘ G) (closure U) := by
  have hcont (v : ℝ → X P) (hv : ContDiffOn ℝ ∞ v (I : Set ℝ)) :
      ContinuousOn (joint v ∘ G) (closure U) :=
    (joint_cont hv.continuousOn).comp (fun _ hy => (hG _ hy).continuousAt.continuousWithinAt) hb
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hcont _ hu.smooth
  | succ n ih =>
    have hd := ih hu.derivative.down
    obtain ⟨hc,p,hp,hq⟩ := hu
    let K := fun y => (jointD u (G y).1 (G y).2 (fun i => p i (G y).1)).comp (fderiv ℝ G y)
    have hK : ContDiffOn ℝ n K (closure U) := by
      rw [contDiffOn_clm_apply]
      intro w
      have hdG : ContDiffOn ℝ n (fun y => fderiv ℝ G y w) (closure U) :=
        fun y hy => (((hG y hy).fderiv_right (by simp : (n:ℕ∞ω)+1 ≤ ∞)).clm_apply
          contDiffAt_const).contDiffWithinAt
      have hh (i : Fin N) : ContDiffOn ℝ n
          (fun y => joint (p i) (G y) * (fderiv ℝ G y w).2 i) (closure U) :=
        (ih (hq i)).mul ((EuclideanSpace.proj i : E N →L[ℝ] ℝ).contDiff.comp_contDiffOn hdG.snd)
      refine (hd.mul hdG.fst |>.add (ContDiffOn.sum (s := Finset.univ)
        (f := fun i y => joint (p i) (G y) * (fderiv ℝ G y w).2 i) (fun i _ => hh i))).congr ?_
      intro y _
      simp [K,jointD,joint,atForm]
    refine succ_on (G := K) (up_to_closure ho hs (hcont u hc) ?_ hK.continuousOn) hK
    intro y hy
    have h := hm hy
    exact (joint_deriv ((hc.contDiffAt (I.isOpen.mem_nhds h.1)).differentiableAt (by simp))
      h.2 (hp _ h.1)).comp y ((hG y (subset_closure hy)).differentiableAt (by simp)).hasFDerivAt

lemma smooth_composition (ho : IsOpen U) (hs : Convex ℝ U)
    (hG : ∀ y ∈ closure U, ContDiffAt ℝ ∞ G y)
    (hm : MapsTo G U ((I : Set ℝ) ×ˢ P.d.Ω))
    (hb : MapsTo G (closure U) ((I : Set ℝ) ×ˢ P.d.closed))
    (hu : ∀ n, Curve I P n u) : ContDiffOn ℝ ∞ (joint u ∘ G) (closure U) :=
  contDiffOn_infty.mpr fun n => compose_curve ho hs hG hm hb (hu n)

end Corner.Up

