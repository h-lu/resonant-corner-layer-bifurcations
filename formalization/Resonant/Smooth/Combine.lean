module
public import Resonant.Smooth.Ambient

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


variable [FiniteDimensional ℝ A] {K D : Set A}

lemma combine (hc : IsCompact K) (f : A → ℝ)
    (h : ∀ x ∈ K, ∃ g : A → ℝ, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ D → g y = f y) :
    ∃ g : A → ℝ, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ (y ∈ D → g y = f y) := by
  classical
  choose! g hg he using h
  choose! b hb _ hs _ h1 using fun x hx =>
    exists_contDiff_tsupport_subset (n := ⊤) (show {y | ContDiffAt ℝ ∞ (g x) y ∧
      (y ∈ D → g x y = f y)} ∈ 𝓝 x from (hg x hx).and (he x hx))
  have hreg (x) (hx : x ∈ K) : ContDiff ℝ ∞ (b x) := hs x hx
  let U := fun x => {y | b x y ≠ 0}
  have hU (x) (hx : x ∈ K) : U x ∈ 𝓝 x :=
    (hreg x hx).continuous.continuousAt.eventually_ne (by rw [h1 x hx]; norm_num)
  obtain ⟨s,hS,hcov⟩ := hc.elim_nhds_subcover U hU
  let Q := fun y => ∑ i ∈ s, (b i y)^2
  let R := fun y => ∑ i ∈ s, (b i y)^2 * g i y
  have hQ : ContDiff ℝ ∞ Q := ContDiff.sum fun i hi => (hreg i (hS i hi)).pow 2
  have hR : ContDiff ℝ ∞ R := by
    refine ContDiff.sum (f := fun i y => (b i y)^2 * g i y) fun i hi =>
      contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases h : y ∈ tsupport (b i)
    · exact ((hreg i (hS i hi)).contDiffAt.pow 2).mul (hb i (hS i hi) h).1
    · apply (show ContDiffAt ℝ ∞ (0 : A → ℝ) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      simp [hz]
  refine ⟨fun y => R y / Q y,fun x hx => ?_⟩
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hcov hx)
  have hp : 0 < Q x := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,hi,sq_pos_of_ne_zero (show b i x ≠ 0 from hm)⟩
  filter_upwards [hQ.continuous.continuousAt.eventually_ne hp.ne'] with y hy
  refine ⟨hR.contDiffAt.div hQ.contDiffAt hy,fun h => ?_⟩
  have hh : R y = Q y * f y := by
    unfold R Q
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hz : b j y = 0
    · simp [hz]
    · rw [(hb j (hS j hj) (subset_tsupport _ hz)).2 h]
  rw [hh,mul_div_cancel_left₀ _ hy]

lemma represent_curve (hu : ∀ n, Curve I P n u) (h0 : (0:ℝ) ∈ I) :
    ∃ W : Family N, (∀ᶠ t in 𝓝 0, ∀ x : P.d.closed, W t x = u t x) ∧
      ∀ᶠ t in 𝓝 0, ∀ x ∈ P.d.closed, ContDiffAt ℝ ∞ (Function.uncurry W) (t,x) := by
  let K := ({0} : Set ℝ) ×ˢ P.d.closed
  have hk : IsCompact K := isCompact_singleton.prod P.ok.compact
  obtain ⟨g,hg⟩ := combine (D := {y : ℝ × E N | y.2 ∈ P.d.closed}) hk (joint u)
    (fun ⟨t,x⟩ h => local_joint hu (show t ∈ I from (show t = 0 from h.1).symm ▸ h0) h.2)
  let T := {y : ℝ × E N | ContDiffAt ℝ ∞ g y ∧ (y.2 ∈ P.d.closed → g y = joint u y)}
  have hm : K ⊆ interior T := fun _ hx => mem_interior_iff_mem_nhds.mpr (hg _ hx)
  obtain ⟨U,V,ho,_,hU,hV,hs⟩ := generalized_tube_lemma isCompact_singleton P.ok.compact
    isOpen_interior hm
  have h (t) (ht : t ∈ U) (x) (hx : x ∈ P.d.closed) : (t,x) ∈ T :=
    interior_subset (hs (show (t,x) ∈ U ×ˢ V from ⟨ht,hV hx⟩))
  refine ⟨Function.curry g,?_,?_⟩
  · filter_upwards [ho.mem_nhds (hU (mem_singleton (0:ℝ)))] with t ht x
    exact ((h t ht x x.2).2 x.2).trans (extn_eq _ x.2)
  · filter_upwards [ho.mem_nhds (hU (mem_singleton (0:ℝ)))] with t ht x hx
    exact (h t ht x hx).1

lemma smooth_arc {a : ℝ} (hg : Smooth P.d.closed g) (c : Arc (restricted P hg) a z w) :
    ∃ W : Family N, c.Rep W ∧
      ∀ᶠ t in 𝓝 0, ∀ x ∈ P.d.closed, ContDiffAt ℝ ∞ (Function.uncurry W) (t,x) := by
  obtain ⟨I,h0,hI⟩ := curve_arc hg c
  exact represent_curve hI h0

end Corner.Up

