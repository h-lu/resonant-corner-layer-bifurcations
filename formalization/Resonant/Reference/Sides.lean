module
public import Resonant.Reference.Region

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}

lemma halves (hc : IsCompact K) (hr : Smooth K ρ)
    (h : ∀ σ, Side σ → ∀ S ⊆ K, IsCompact S → (∀ x ∈ S, 0 ≤ σ * ρ x) →
      Est S L a f) : Est K L a f := by
  have ht : ContinuousOn ρ K := fun _ hx => (hr _ hx).continuousAt.continuousWithinAt
  have hl : IsCompact {x ∈ K | ρ x ≤ 0} :=
    hc.of_isClosed_subset (hc.isClosed.isClosed_le ht continuousOn_const) fun _ hx => hx.1
  have hu : IsCompact {x ∈ K | 0 ≤ ρ x} :=
    hc.of_isClosed_subset (hc.isClosed.isClosed_le continuousOn_const ht) fun _ hx => hx.1
  have hn := h (-1) (Or.inl rfl) {x ∈ K | ρ x ≤ 0} (fun _ hx => hx.1) hl fun x hx => by simpa using hx.2
  have hp := h 1 (Or.inr rfl) {x ∈ K | 0 ≤ ρ x} (fun _ hx => hx.1) hu fun x hx => by simpa using hx.2
  refine (hn.join hp).restrict fun x hx => ?_
  exact (le_total (ρ x) 0).imp (fun hv => ⟨hx,hv⟩) (fun hv => ⟨hx,hv⟩)

lemma halves_strict (hc : IsCompact K) (hr : Smooth K ρ) (hn : ∀ x ∈ K, ρ x ≠ 0)
    (h : ∀ σ, Side σ → ∀ S ⊆ K, IsCompact S → (∀ x ∈ S, 0 < σ * ρ x) →
      Est S L a f) : Est K L a f := by
  refine halves hc hr fun σ hσ S hs hc hs' => h _ hσ _ hs hc fun x hx =>
    lt_of_le_of_ne (hs' x hx) (Ne.symm (mul_ne_zero ?_ (hn x (hs hx))))
  rcases hσ with rfl|rfl <;> norm_num

lemma both_scan (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K)
    (hr : Smooth O ρ) (hy : Both O i Y) :
    Est K 1 (-(i:ℝ)) (fun h => sample ρ h Y) := by
  apply halves hc (ρ := ρ) (fun _ hx => hr _ (hk hx))
  intro σ hσ S hs hc hs'
  have h := scan_nat ho (hs.trans hk) hc hr zero_lt_one hσ hs' (hy _ hσ)
  unfold scan at h
  simpa only [Real.rpow_one,neg_one_mul] using h

lemma both_away (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K)
    (hr : Smooth O ρ) (hn : ∀ x ∈ K, ρ x ≠ 0) (hy : Both O m Y) :
    Est K 0 (-(m:ℝ)) (fun h => sample ρ h Y) := by
  apply halves_strict hc (fun _ hx => hr _ (hk hx)) hn
  intro σ hσ S hs hc hs'
  have h := scan_away ho (hs.trans hk) hc hr zero_lt_one hσ hs' (hy _ hσ)
  unfold scan at h
  simpa only [Real.rpow_one,neg_one_mul] using h

/-- Data needed for estimating the finite sums in either region. -/
structure View (O K : Set (E N)) (ρ : Field N) (L : ℝ) : Prop where
  op : IsOpen O
  sub : K ⊆ O
  compact : IsCompact K
  smooth : Smooth O ρ
  loss : 0 ≤ L
  get : ∀ i : ℕ, ∀ Y, Both O i Y → Est K L (-(i:ℝ)) (fun h => sample ρ h Y)

lemma view_full (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K)
    (hr : Smooth O ρ) : View O K ρ 1 :=
  ⟨ho,hk,hc,hr,zero_le_one,fun _ _ hy => both_scan ho hk hc hr hy⟩

lemma view_away (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K)
    (hr : Smooth O ρ) (hn : ∀ x ∈ K, ρ x ≠ 0) : View O K ρ 0 := by
  refine ⟨ho,hk,hc,hr,le_rfl,fun i Y hy => ?_⟩
  simpa only [Int.cast_natCast] using both_away ho hk hc hr hn hy

lemma View.one (h : View O K ρ L) (hy : Both O 1 Y) :
    Est K L (-1) (fun h => sample ρ h Y) := by
  simpa only [Nat.cast_one] using h.get 1 Y hy

lemma View.zero (h : View O K ρ L) (hy : Both O 0 Y) :
    Est K L 0 (fun h => sample ρ h Y) := by
  simpa only [Nat.cast_zero, neg_zero] using h.get 0 Y hy

lemma View.fixed (h : View O K ρ L) (hp : Smooth O p) : Est K L 0 (fixed p) :=
  (fixed_est h.compact (p := p) fun _ hx => hp _ (h.sub hx)).loss h.loss

end Corner.RefBuild
