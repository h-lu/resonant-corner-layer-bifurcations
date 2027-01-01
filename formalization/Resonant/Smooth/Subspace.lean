module
public import Resonant.Smooth.Traces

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


lemma sub_deriv {U : Submodule ℝ A} (hc : IsClosed (U : Set A)) {w : ℝ → U}
    (h : DifferentiableAt ℝ (fun s => (w s : A)) t) :
    DifferentiableAt ℝ w t ∧ (↑(deriv w t) : A) = deriv (fun s => (w s : A)) t := by
  have hh := h.hasDerivAt.tendsto_slope_zero
  have ht : deriv (fun s => (w s : A)) t ∈ U :=
    hc.mem_of_tendsto hh (Eventually.of_forall
      fun r => U.smul_mem _ (U.sub_mem (w _).property (w t).property))
  have he : HasDerivAt w (⟨_,ht⟩ : U) t :=
    hasDerivAt_iff_tendsto_slope_zero.mpr (tendsto_subtype_rng.mpr hh)
  exact ⟨he.differentiableAt,congrArg Subtype.val he.deriv⟩

lemma sub_smooth {U : Submodule ℝ A} (hc : IsClosed (U : Set A)) (w : ℝ → U)
    (h : ContDiffOn ℝ ∞ (fun s => (w s : A)) (I : Set ℝ)) : ContDiffOn ℝ ∞ w (I : Set ℝ) := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => tendsto_subtype_rng.mpr (h.continuousOn _ hx)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen I.isOpen]
    have h' := (contDiffOn_succ_iff_deriv_of_isOpen (n := ∞) I.isOpen).mp
      (show ContDiffOn ℝ (∞+1) (fun s => (w s : A)) (I : Set ℝ) by simpa)
    have hd (x) (hx : x ∈ I) := sub_deriv (w := w) hc
      (h'.1.differentiableAt (I.isOpen.mem_nhds hx))
    exact ⟨fun x hx => (hd x hx).1.differentiableWithinAt,by simp,
      ih _ (h'.2.2.congr fun x hx => (hd x hx).2)⟩

lemma closed_lift [CompleteSpace A] [CompleteSpace B']
    (L : A →L[ℝ] X P) (M : B' →L[ℝ] X P) (hM : Function.Injective M)
    (h : ∀ a, ∃ b, M b = L a) : ∃ T : A →L[ℝ] B', ∀ a, M (T a) = L a := by
  choose T hT using h
  let G : A →ₗ[ℝ] B' := {
    toFun := T
    map_add' := fun a b => hM (by rw [hT,map_add,map_add,hT,hT])
    map_smul' := fun c a => hM (by simp only [hT,map_smul,RingHom.id_apply]) }
  have he (a) : M (G a) = L a := hT a
  refine ⟨⟨G,G.continuous_of_seq_closed_graph ?_⟩,he⟩
  intro V x y hx hy
  apply hM
  have h₁ := (L.continuous.tendsto _).comp hx
  have h₂ := (M.continuous.tendsto _).comp hy
  exact (tendsto_nhds_unique_of_eventuallyEq h₂ h₁
    (Eventually.of_forall fun i => he _)).trans (he x).symm

end Corner.Up

