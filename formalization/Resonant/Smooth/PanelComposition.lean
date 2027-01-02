module
public import Resonant.Smooth.PanelDerivative
public import Resonant.Smooth.Composition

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

variable [FiniteDimensional ℝ A] {U : Set A} {G : A → Y × E N}

lemma compose_panel (ho : IsOpen U) (hs : Convex ℝ U)
    (hG : ∀ y ∈ closure U, ContDiffAt ℝ ∞ G y)
    (hm : MapsTo G U ((I : Set Y) ×ˢ P.d.Ω))
    (hb : MapsTo G (closure U) ((I : Set Y) ×ˢ P.d.closed))
    (hu : Panel I P n u) : ContDiffOn ℝ n (jointY u ∘ G) (closure U) := by
  have hcont (v : Y → X P) (hv : ContDiffOn ℝ ∞ v (I : Set Y)) :
      ContinuousOn (jointY v ∘ G) (closure U) :=
    (jointY_cont hv.continuousOn).comp (fun _ hy => (hG _ hy).continuousAt.continuousWithinAt) hb
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hcont _ hu.smooth
  | succ n ih =>
    have hd : ContDiffOn ℝ n (fun y => front u (G y).1 (G y).2) (closure U) :=
      contDiffOn_clm_apply.mpr fun w => ih (hu.derivative w).down
    obtain ⟨hc,p,hp,hq⟩ := hu
    let K := fun y => (jointYD u p (G y)).comp (fderiv ℝ G y)
    have hK : ContDiffOn ℝ n K (closure U) := by
      rw [contDiffOn_clm_apply]
      intro w
      have hdG : ContDiffOn ℝ n (fun y => fderiv ℝ G y w) (closure U) :=
        fun y hy => (((hG y hy).fderiv_right (by simp : (n:ℕ∞ω)+1 ≤ ∞)).clm_apply
          contDiffAt_const).contDiffWithinAt
      have hh (i : Fin N) : ContDiffOn ℝ n
          (fun y => jointY (p i) (G y) * (fderiv ℝ G y w).2 i) (closure U) :=
        (ih (hq i)).mul ((EuclideanSpace.proj i : E N →L[ℝ] ℝ).contDiff.comp_contDiffOn hdG.snd)
      refine (hd.clm_apply hdG.fst |>.add (ContDiffOn.sum (s := Finset.univ)
        (f := fun i y => jointY (p i) (G y) * (fderiv ℝ G y w).2 i) (fun i _ => hh i))).congr ?_
      intro y _
      simp [K,jointYD,back,jointY,atForm]
    refine succ_on (G := K) (up_to_closure ho hs (hcont u hc) ?_ hK.continuousOn) hK
    intro y hy
    have h := hm hy
    exact (jointY_deriv hc (fun i => (hq i).smooth) hp h.1 h.2).comp y ((hG y (subset_closure hy)).differentiableAt (by simp)).hasFDerivAt

lemma smooth_panel (ho : IsOpen U) (hs : Convex ℝ U)
    (hG : ∀ y ∈ closure U, ContDiffAt ℝ ∞ G y)
    (hm : MapsTo G U ((I : Set Y) ×ˢ P.d.Ω))
    (hb : MapsTo G (closure U) ((I : Set Y) ×ˢ P.d.closed))
    (hu : ∀ n, Panel I P n u) : ContDiffOn ℝ ∞ (jointY u ∘ G) (closure U) :=
  contDiffOn_infty.mpr fun n => compose_panel ho hs hG hm hb (hu n)


end Corner.Up
