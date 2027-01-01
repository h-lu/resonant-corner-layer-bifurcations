module
public import Resonant.RootMotion.Slice

@[expose] public noncomputable section
namespace Corner.RootMotion
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)

variable {I : Set ℝ}

lemma switch (hc : IsPreconnected I) (ha : a ∈ I) (hb : b ∈ I) {P : ℝ → Prop}
    (h₁ : P a) (h₂ : ¬P b) :
    ∃ t ∈ I, ¬ ∀ᶠ s in 𝓝[I] t, (P t ↔ P s) := by
  by_contra! h
  apply h₂
  exact (hc.induction₂ (fun a b => P a ↔ P b) h
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hb).mp h₁

lemma Slice.positive (hs : Slice F r t) (ht : ∀ s ∈ I, Slice F r s)
    (hx : x ∈ zeros F r t) (hg : simple F t x) (hn : marked F t x n) :
    ∀ᶠ s in 𝓝[I] t, present F r n s := by
  obtain ⟨γ,hγ⟩ := hs.branch hx hg
  have he : Tendsto (fun s => (s,γ s)) (𝓝 t) (𝓝 (t,x)) := by
    simpa only [id_eq, hγ.starts] using tendsto_id.prodMk_nhds hγ.cont.tendsto
  have hl : ∀ᶠ s in 𝓝 t, ‖γ s‖ < r :=
    hγ.cont.norm.eventually (gt_mem_nhds (by change ‖γ t‖ < r; rw [hγ.starts]; exact hs.inside x hx))
  have hi := he.eventually (hs.regular_mark hx hg hn)
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds,hγ.solves.filter_mono nhdsWithin_le_nhds,
    hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h₁ h₂ h₃ h₄
  have h₅ : γ s ∈ zeros F r s := ⟨h₃.le,h₂⟩
  obtain ⟨j,hj⟩ := (ht s h₄).index _ h₅
  exact ⟨_,h₅,(h₁ _ hj) ▸ hj⟩

def affects (F : ℝ → E k → E k) (r : ℝ) (n : ℕ) (t : ℝ) (x : E k) :=
  x ∈ zeros F r t ∧ ¬simple F t x ∧
    ∃ᶠ p in 𝓝 (t,x), F p.1 p.2 = 0 ∧ marked F p.1 p.2 n

lemma Slice.locally (hs : Slice F r t) (ht : ∀ s ∈ I, Slice F r s)
    (h : ¬ ∃ x, affects F r n t x) :
    ∀ᶠ s in 𝓝[I] t, (present F r n t ↔ present F r n s) := by
  have hu (x : E k) (hx : x ∈ zeros F r t) (hg : ¬simple F t x) :
      ∀ᶠ p in 𝓝 (t,x), ¬(F p.1 p.2 = 0 ∧ marked F p.1 p.2 n) :=
    not_frequently.mp fun he => h ⟨x,hx,hg,he⟩
  by_cases ha : present F r n t
  · obtain ⟨x,hx,hn⟩ := ha
    have hg : simple F t x := by
      by_contra hh
      exact (hu x hx hh).self_of_nhds ⟨hx.2,hn⟩
    exact (hs.positive ht hx hg hn).mono fun _ hh => iff_of_true ⟨x,hx,hn⟩ hh
  have he : ∀ᶠ s in 𝓝 t, ∀ y ∈ zeros F r s, ¬marked F s y n := by
    apply hs.uniform
    intro x hx
    by_cases hg : simple F t x
    · obtain ⟨j,hj⟩ := hs.index x hx
      filter_upwards [hs.regular_mark hx hg hj] with p hp _ hn
      exact ha ⟨x,hx,(hp _ hn).symm ▸ hj⟩
    filter_upwards [hu x hx hg] with p hp hz hm
    exact hp ⟨hz,hm⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
  exact iff_of_false ha (by rintro ⟨y,hy,hn⟩; exact hs y hy hn)

theorem crossing (hc : IsPreconnected I) (ht : ∀ s ∈ I, Slice F r s)
    (ha : a ∈ I) (hb : b ∈ I) (h₁ : present F r n a) (h₂ : ¬present F r n b) :
    ∃ t ∈ I, ∃ x, affects F r n t x := by
  obtain ⟨t,hs,he⟩ := switch hc ha hb h₁ h₂
  exact ⟨t,hs,by_contra fun hh => he ((ht t hs).locally ht hh)⟩

end Corner.RootMotion
