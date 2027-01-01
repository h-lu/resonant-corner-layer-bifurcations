module
public import Resonant.Elliptic.Gradient
public import TauCeti.Analysis.PDE.Regularity.Hessian.Classical

/-! Classical second derivatives in the physical interior. -/
public noncomputable section
namespace Corner.Elliptic
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
variable {N n : ℕ}
open TauCeti.MeasureTheory
variable {O : Opens (E N)} {u : W O} {A : Coeff N} {V : Field N} {x : E N} {r : ℝ}

lemma half_of_lip {F : Type*} [PseudoMetricSpace F] {f : E N → F} {K : ℝ≥0}
    {S : Set (E N)} (hf : LipschitzOnWith K f S) (hs : S ⊆ ball x (1/2)) :
    ∃ L, HolderOnWith L half f S := by
  have h₁ : ∀ y ∈ S, ∀ z ∈ S, edist y z ≤ ((1:ℝ≥0) : ENNReal) := by
    intro y hy z hz
    have a := Metric.mem_ball.mp (hs hy)
    have b := Metric.mem_ball.mp (hs hz)
    have hh : dist y z ≤ 1 := by linarith [dist_triangle_right y z x]
    rw [edist_dist,ENNReal.coe_one,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hh
  exact ⟨_,(holderOnWith_one.mpr hf).of_le h₁ half_lt_one.le⟩

lemma half_of_c1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E N → F}
    (hf : ContDiffOn ℝ 1 f (O : Set (E N))) : LocHalf O f := by
  intro x hx
  obtain ⟨K,T,hT,hK⟩ := (hf.contDiffAt (O.isOpen.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨T ∩ ball x (1/2),inter_mem hT (ball_mem_nhds x (by norm_num)),
    half_of_lip (hK.mono inter_subset_left) inter_subset_right⟩

lemma laplace_bounds (hv : ContinuousOn V (O : Set (E N))) (h : ∃ C, ∀ x ∈ O, ‖V x‖ ≤ C) :
    Bounds O (fun _ => 1) V :=
  ⟨⟨1,1,uniformlyEllipticOn_const_one_one _⟩,aestronglyMeasurable_const,
    hv.aestronglyMeasurable O.isOpen.measurableSet,h,⟨0,(LipschitzWith.const _).lipschitzOnWith⟩⟩

lemma interior_succ {O : Opens (E (n+1))} {u : W O} {V : Field (n+1)}
    (hV : ContDiffOn ℝ 1 V (O : Set (E (n+1)))) (hb : ∃ C, ∀ x ∈ O, ‖V x‖ ≤ C)
    (hu : Equation (fun _ => 1) V u) :
    ContDiffOn ℝ 2 (precise u) (O : Set (E (n+1))) ∧
    (∀ x ∈ O, Lap (precise u) x = V x * precise u x) ∧
    ⇑(W1p.gradient u) =ᵐ[volume.restrict (O : Set (E (n+1)))] gradient (precise u) := by
  have h := laplace_bounds hV.continuousOn hb
  obtain ⟨hg,hg'⟩ := precise_smooth (holder_grad h hu)
  let f := fun x => -(V x * precise u x)
  have hm : MemLp f 2 (volume.restrict (O : Set (E (n+1)))) :=
    (show MemLp (fun x => V x * precise u x) 2 _ from
      h.lp.mul ((Lp.memLp _).ae_eq (ae_precise u))).neg
  have hs (v : W₀ O) : energyFormH1 (fun _ => 1) 0 0 u (v : W O) =
      ∫ x in (O : Set (E (n+1))), f x * W1p.value (v : W O) x := by
    refine (source h hu v).trans (integral_congr_ae ?_)
    filter_upwards [ae_precise u] with y hy
    simp [f,hy]
  obtain ⟨h₂,he⟩ := contDiffOn_preciseRepresentative_and_neg_laplacian_eq
    half_pos' half_lt_one hm hs le_rfl (half_of_c1 (hV.mul hg).neg)
  refine ⟨h₂,fun y hy => neg_injective (he y hy),(ae_grad u).trans ?_⟩
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
  exact (hg' hy).symm

lemma interior_classical (hN : 0 < N) (hV : ContDiffOn ℝ 1 V (O : Set (E N)))
    (hb : ∃ C, ∀ x ∈ O, ‖V x‖ ≤ C) (hu : Equation (fun _ => 1) V u) :
    ContDiffOn ℝ 2 (precise u) (O : Set (E N)) ∧
    (∀ x ∈ O, Lap (precise u) x = V x * precise u x) ∧
    ⇑(W1p.gradient u) =ᵐ[volume.restrict (O : Set (E N))] gradient (precise u) := by
  cases N with
  | zero => exact (Nat.lt_irrefl _ hN).elim
  | succ n => exact interior_succ hV hb hu

end Corner.Elliptic
