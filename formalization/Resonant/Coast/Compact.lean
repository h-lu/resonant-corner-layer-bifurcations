module
public import Resonant.Coast.Pull
public import Resonant.Mobile.Algebra

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

variable {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] {A : Set Z}

/-- Test an eventual uniform property by moving points. -/
lemma uniform (hA : IsCompact A) {P : ℕ → Z → Prop}
    (h : ∀ {σ : ℕ → ℕ}, Tendsto σ atTop atTop → ∀ {X : ℕ → Z} {x}, (∀ i, X i ∈ A) →
      x ∈ A → Tendsto X atTop (𝓝 x) → ∀ᶠ i in atTop, P (σ i) (X i)) :
    ∀ᶠ i in atTop, ∀ x ∈ A, P i x := by
  by_contra hh
  have hf := frequently_atTop.mp (not_eventually.mp hh)
  push Not at hf
  choose σ hσ X hx hn using hf
  have ht : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  obtain ⟨x,hx',τ,hτ,he⟩ := hA.tendsto_subseq hx
  obtain ⟨i,hi⟩ := (h (ht.comp hτ.tendsto_atTop) (fun i => hx _) hx' he).exists
  exact hn _ hi

lemma bounded (hA : IsCompact A) {F : ℕ → Z → ℝ}
    (h : ∀ {σ : ℕ → ℕ}, Tendsto σ atTop atTop → ∀ {X : ℕ → Z} {x}, (∀ i, X i ∈ A) →
      x ∈ A → Tendsto X atTop (𝓝 x) → ∃ c, Tendsto (fun i => F (σ i) (X i)) atTop (𝓝 c)) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ x ∈ A, F i x ≤ C := by
  by_contra! hh
  have hf (i : ℕ) := frequently_atTop.mp (hh (i+1) (by positivity)) i
  choose σ hσ X hx hn using hf
  have ht : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  obtain ⟨x,hx',τ,hτ,he⟩ := hA.tendsto_subseq hx
  obtain ⟨c,hc⟩ := h (ht.comp hτ.tendsto_atTop) (fun i => hx _) hx' he
  obtain ⟨i,hi,hu⟩ := ((hc.eventually (Iio_mem_nhds (lt_add_one c))).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hτ.tendsto_atTop).eventually
      (eventually_ge_atTop c))).exists
  change F (σ (τ i)) (X (τ i)) < c+1 at hi
  change c ≤ τ i at hu
  linarith [hn (τ i)]

lemma pulled (M : Motion atTop B d P Q) (hq : Smooth d.closed q) (hx : ∀ i, X i ∈ d.closed)
    (hx' : x ∈ d.closed) (ht : Tendsto X atTop (𝓝 x)) (n : ℕ) :
    Tracks atTop (fun i => P i (X i)) x n (fun i => q ∘ Q i) q := by
  have hm := M.inverse (Eventually.of_forall hx) ht n
  exact (Tracks.fixed (hq _ hx') hm.value n (Eventually.of_forall fun i =>
    hq _ ((M.coord i).backward _ ((M.coord i).forward _ (hx i)).2.1).2.1)).comp hm

lemma bound_pulled (M : Motion atTop B d P Q) (hq : Smooth d.closed q) (j : ℕ) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ y ∈ (B i).closed, ‖iteratedFDeriv ℝ j (q ∘ Q i) y‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := bounded M.limit.compact
    (F := fun i z => ‖iteratedFDeriv ℝ j (q ∘ Q i) (P i z)‖)
    (fun {_} ht' {_ _} hx hx' ht => ⟨_,((pulled (M.reindex ht') hq hx hx' ht j).atOrder _ le_rfl).norm⟩)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi y hy
  have h₀ := (M.coord i).backward _ hy
  simpa only [h₀.2.2] using hi _ h₀.2.1

lemma lower (M : Motion atTop B d P Q) (hq : Smooth d.closed q)
    (hu : ∀ x ∈ frontier d.Ω, ‖gradient q x‖ = 1) :
    ∀ᶠ i in atTop, ∀ y ∈ frontier (B i).Ω, 1/2 ≤ ‖gradient (q ∘ Q i) y‖ := by
  have h : ∀ᶠ i in atTop, ∀ x ∈ frontier d.Ω, 1/2 ≤ ‖gradient (q ∘ Q i) (P i x)‖ := by
    apply uniform (wall_compact M.limit)
    intro σ hσ X x hx hx' ht
    have hh := (pulled (M.reindex hσ) hq (fun i => frontier_subset_closure (hx i))
      (frontier_subset_closure hx') ht 1).diff.value.norm
    simp only [← TauCeti.norm_gradient_eq_norm_fderiv,hu _ hx'] at hh
    exact hh.eventually (Ici_mem_nhds (by norm_num))
  filter_upwards [h] with i hi y hy
  have h₀ := (M.coord i).backward _ (frontier_subset_closure hy)
  simpa only [h₀.2.2] using hi _ (edge_map (M.coord i).symm (M.valid i) M.limit hy)

end Corner.Coast
