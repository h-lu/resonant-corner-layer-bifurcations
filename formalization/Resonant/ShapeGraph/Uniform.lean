module
public import Resonant.ShapeGraph.Scales

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}


abbrev copy (U : ℝ → Levels) (n m : ℕ) (σ : Bool) := fun x h => U x h n m σ

structure Uniform (v : Normal) (K : Set ℝ) (Y : ℝ → Cylinder) (U : ℝ → Levels)
    (r C ε : ℝ) : Prop where
  size : Range v.a r C ε
  tor : ∀ x ∈ K, (Y x).toroidal = true
  shape : ∀ x ∈ K, (Y x).ρ = x
  control : ∀ x ∈ K, Centers.Control v (Y x) (U x) ε r C
  info : ∀ n m σ, Info K v.a r C ε n m (copy U n m σ)

lemma uniform (ha : 0 < v.a) (hk : IsCompact K)
    (ht : ∀ x ∈ K, (Y x).toroidal = true) (hx : ∀ x ∈ K, (Y x).ρ = x)
    (hz : ∀ x ∈ K, betaZero v (Y x) = 0) (hb : ShapeBounds v K Y U W) :
    ∃ r C ε, Uniform v K Y U r C ε := by
  obtain ⟨c,hc,C,hC,ε,hε,hl,he,hs,hu,_⟩ := hb K hk (Subset.refl _)
  obtain ⟨r,hr,δ,hd,R,hw⟩ := smaller ha hc hC hε
  have hsub : Ioo 0 δ ⊆ Ioo 0 ε := Ioo_subset_Ioo le_rfl hd
  have lip (n m σ) : LocallyLipschitzOn (K ×ˢ Ioo 0 δ) (Function.uncurry (copy U n m σ)) :=
    (hl n m σ).mono (Set.prod_mono (Subset.refl _) hsub)
  have hn {x : ℝ} (hk' : x ∈ K) {h : ℝ} {n m : ℕ}
      (hi : |mainTerm v.a n m x h| ≤ r) :
      NearEnergy v (Y x) (U x) c h n m :=
    ⟨.inl (ht x hk'),.inl (by rw [comparison (hz x hk') (hx x hk')]; exact hi.trans hr)⟩
  have near {x : ℝ} (hk' : x ∈ K) {h : ℝ} (hh : h ∈ Ioo 0 δ) {n m : ℕ}
      (hi : |mainTerm v.a n m x h| ≤ r) (σ : Bool) :
      |U x h n m σ - mainTerm v.a n m x h| ≤ C*h^2 := by
    have hd' := (he x hk' h (hsub hh)).1.2.2 n m (hn hk' hi) σ
    rwa [comparison (hz x hk') (hx x hk')] at hd'
  refine ⟨r,C,δ,R,ht,hx,?_,?_⟩
  · intro x hxx
    refine ⟨R.endpt,R.radius,hC,?_,?_⟩
    · intro n m _ h hh hi σ
      rw [← main_eq,hx x hxx] at hi ⊢
      exact (near hxx hh (hi.trans (by linarith [R.radius])) σ).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [hh.1,(hw h hh).1]) hC.le)
    intro n m hm σ
    refine ⟨section_lip (lip n m σ) hxx,?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs x hxx),
      ae_restrict_mem measurableSet_Ioo] with h h₁ h₂ hi
    have hg : drift v (Y x) C * h ≤ r/2 := by
      simpa [drift,hz x hxx,avg] using (hw h h₂).2
    exact rises_at hC hr R.narrow ⟨h₂.1,(hw h h₂).1⟩ hg (he x hxx h (hsub h₂)).1
      hm hi (fun hh => h₁ n m hh σ)
  intro n m σ
  refine ⟨lip n m σ,fun _ hxx _ hh hi => near hxx hh hi.le σ,?_,?_⟩
  · intro x hxx
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs x hxx)] with h hg hi
    exact time (hx x hxx) (ht x hxx) (hg n m (hn hxx hi.le) σ)
  intro h hh
  filter_upwards [hu h (hsub hh),ae_restrict_mem hk.measurableSet] with x hg hxx hi
  obtain ⟨h₁,h₂⟩ := hg n m (hn hxx hi.le) σ
  exact shape (hx x hxx) h₁ h₂


end Corner.ShapeGraph
