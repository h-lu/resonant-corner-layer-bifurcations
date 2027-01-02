module
public import Resonant.FirstTrace.Jet
public import Resonant.Annulus.Variation

@[expose] public noncomputable section
namespace Corner.FirstTrace
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
open Away Isolate RankOne Directional
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {t h a b c C K L P p : ℝ} {I : Set ℝ} {m : ℝ → ℝ → X} {u v w : ℝ → X}
  {ι : Type} {R : Regime ι} {G : ι → ℝ → ℝ → X} {F : ι → ℝ → X} {n k : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : ℝ → X → Y}
    {x : X} {D : Set X} {w₀ : X → Y} {M : ℝ × X → ℝ} {F₁ : ℝ → X → ℝ} {j : ℕ}
    {u₀ : X → ℝ}

def Thick {X : Type} [TopologicalSpace X] (D : Set X) := D ⊆ closure (interior D)

lemma closed {N : ℕ} {d : Data N} (hd : Geometry d) : Thick d.closed :=
  closure_mono (interior_maximal subset_closure hd.isOpen)

lemma interval (ha : 0 < a) (p : ℝ) : Thick (timeBox a p) := by
  have h₀ := Real.rpow_pos_of_pos ha p
  refine subset_trans ?_ (closure_mono (interior_maximal Ioo_subset_Icc_self isOpen_Ioo))
  change Icc (-(a ^ p)) (a ^ p) ⊆ closure (Ioo (-(a ^ p)) (a ^ p))
  rw [closure_Ioo (by linarith : -(a ^ p) ≠ a ^ p)]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma Thick.prod {D' : Set Y} (h : Thick D) (h' : Thick D') : Thick (D ×ˢ D') := by
  unfold Thick
  rw [interior_prod_eq,closure_prod_eq]
  exact Set.prod_mono h h'

lemma on_closure {u v : X → Y} (hD : Thick D)
    (hu : ∀ x ∈ D, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ D, ContDiffAt ℝ ∞ v x)
    (he : EqOn u v D) (k : ℕ) :
    EqOn (iteratedFDeriv ℝ k u) (iteratedFDeriv ℝ k v) D := by
  intro x hx
  have hs := (hu _ hx).continuousAt_iteratedFDeriv (k := k) (by simp)
  have ht := (hv _ hx).continuousAt_iteratedFDeriv (k := k) (by simp)
  have := mem_closure_iff_nhdsWithin_neBot.mp (hD hx)
  have hp : iteratedFDeriv ℝ k u =ᶠ[𝓝[interior D] x] iteratedFDeriv ℝ k v := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have hg : u =ᶠ[𝓝 y] v := Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hy)
      fun _ h => he h
    exact (hg.iteratedFDeriv ℝ k).eq_of_nhds
  exact tendsto_nhds_unique (hs.continuousWithinAt.tendsto.congr' hp)
    ht.continuousWithinAt

def Extension (D : Set X) (f g : ℝ → X → Y) :=
  ∀ᶠ a in 𝓝 (0:ℝ), EqOn (f a) (g a) D ∧ ∀ x ∈ D, ContDiffAt ℝ ∞ (f a) x ∧
    ContDiffAt ℝ ∞ (Function.uncurry g) (a,x)

lemma Extension.transfer (he : Extension D f g) (hD : Thick D) (k : ℕ) :
    ∀ᶠ a in 𝓝 (0:ℝ), EqOn (jet f k a) (jet g k a) D := by
  filter_upwards [he] with a ha
  exact on_closure hD (fun x hx => (ha.2 x hx).1)
    (fun x hx => section_smooth (ha.2 x hx).2) ha.1 k

lemma Extension.first (he : Extension D f g) (hD : Thick D) (hd : IsCompact D) (k : ℕ) :
    UniformFirst D (jet f k) (speed (jet g k)) :=
  FiniteMean.first_congr (one hd fun x hx =>
    (smooth k (he.self_of_nhds.2 x hx).2).of_le (by simp)) (he.transfer hD k)



theorem Extension.variation {N : ℕ} {d : Data N} {f g : ℝ → Field N}
    (he : Extension d.closed f g) (hd : Geometry d) :
    FieldVariation d d.closed f (speed g) := by
  have hu := he.self_of_nhds
  refine ⟨fun x hx => speed_smooth (r := ∞) ((hu.2 x hx).2.of_le (by simp)),
    FiniteMean.first_congr (one hd.compact (fun x hx => (hu.2 x hx).2.of_le (by simp)))
      (he.mono fun _ hi => hi.1),
    he.mono fun _ hi x hx => (hi.2 x hx).1,?_,fun h => (Annulus.strict_closure hd h).elim⟩
  intro k
  apply of_remainder
  intro ε hε
  filter_upwards [(he.first (closed hd) hd.compact k).2 ε hε] with a ha x hx
  have h := ha x hx
  rw [exchange (hu.2 x hx).2] at h
  exact h



lemma restrict_norm (h : ContDiffAt ℝ ∞ (Function.uncurry F₁) (a,x)) (k : ℕ) :
    ‖jet F₁ k a x‖ ≤ ‖iteratedFDeriv ℝ k (Function.uncurry F₁) (a,x)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [tensor (h.of_le (by simp))]
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
    (iteratedFDeriv ℝ k (Function.uncurry F₁) (a,x)).le_opNorm (fun i => (0,v i))

lemma speed_norm (h : ContDiffAt ℝ ∞ (Function.uncurry F₁) (0,x)) (k : ℕ) :
    ‖speed (jet F₁ k) x‖ ≤ ‖iteratedFDeriv ℝ (k+1) (Function.uncurry F₁) (0,x)‖ := by
  rw [exchange h]
  have h₁ : speed F₁ = TimeJet.sectionJet (Function.uncurry F₁) 1 0 := by
    ext y
    simp only [speed,TimeJet.sectionJet,iteratedDeriv_one,Function.uncurry_def]
  rw [h₁,add_comm k]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [TimeJet.read_jet (h.of_le (by simp)),← TimeJet.input_norm 1 v]
  exact ContinuousMultilinearMap.le_opNorm ..

lemma Extension.bound {F₁ G₁ : ℝ → X → ℝ}
    (he : Extension D F₁ G₁) (hD : Thick D) (hd : IsCompact D)
    (h₀ : ∀ x ∈ D, ‖iteratedFDeriv ℝ k (Function.uncurry G₁) (0,x)‖ ≤ C)
    (h₁ : ∀ x ∈ D, ‖iteratedFDeriv ℝ (k+1) (Function.uncurry G₁) (0,x)‖ ≤ C) :
    FirstJet D F₁ k C := by
  refine ⟨_,he.first hD hd k,fun x hx => ?_⟩
  have h := (he.self_of_nhds.2 x hx).2
  have eq := (he.transfer hD k).self_of_nhds hx
  exact ⟨(congrArg norm eq).le.trans ((restrict_norm h k).trans (h₀ _ hx)),
    (speed_norm h k).trans (h₁ _ hx)⟩


end Corner.FirstTrace
