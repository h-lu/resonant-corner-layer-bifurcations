module
public import Resonant.Locality.Tube
public import Resonant.Pulse.Test
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}

/-- Uniform radial localization for both tests in an annulus. -/
structure Radii (d : Data N) (χ₁ χ₂ : Line) (a b : ℝ) : Prop where
  pos : 0 < a
  lt : a < b
  bounds : ∀ χ ∈ ({χ₁,χ₂} : Set Line), ∀ y ∈ d.surface, ∀ h > 0, ∀ t,
    χ (Zoom.root d y*t/h) ≠ 0 → t ∈ Icc (a*h) (b*h)

lemma radii (hd : Geometry d)
    (ht : ∀ χ ∈ ({χ₁,χ₂} : Set Line), HasCompactSupport χ ∧ tsupport χ ⊆ Ioi 0) :
    ∃ a b, Radii d χ₁ χ₂ a b := by
  let S := insert 1 (tsupport χ₁ ∪ tsupport χ₂)
  have h₁ := ht χ₁ (by simp)
  have h₂ := ht χ₂ (by simp)
  have hs : IsCompact S := (IsCompact.union h₁.1 h₂.1).insert _
  have hp : S ⊆ Ioi 0 := insert_subset one_pos (union_subset h₁.2 h₂.2)
  have hr : ContinuousOn (Zoom.root d) d.surface :=
    fun _ hy => (Zoom.kappa_around hd hy).self_of_nhds.2.continuousAt.continuousWithinAt
  have hr' (y) (hy : y ∈ d.surface) : 0 < Zoom.root d y :=
    Real.rpow_pos_of_pos (hd.positive y hy) _
  let F : ℝ × E N → ℝ := fun z => z.1 / Zoom.root d z.2
  have hc : ContinuousOn F (S ×ˢ d.surface) :=
    continuousOn_fst.div (hr.comp continuousOn_snd (fun _ h => h.2)) (fun z h => (hr' _ h.2).ne')
  have hm := hs.prod hd.2.2.2.2.2.1
  have hn : (S ×ˢ d.surface).Nonempty :=
    (show S.Nonempty from ⟨1,Or.inl rfl⟩).prod hd.2.2.2.2.1
  obtain ⟨z,hz,hmn⟩ := hm.exists_isMinOn hn hc
  obtain ⟨w,_,hmx⟩ := hm.exists_isMaxOn hn hc
  refine ⟨F z,F w+1,div_pos (hp hz.1) (hr' _ hz.2),(hmx hz).trans_lt (lt_add_one _),?_⟩
  intro χ hχ y hy h hh t ht
  let s := Zoom.root d y*t/h
  have hs' : s ∈ S := by
    have hmem : s ∈ tsupport χ := subset_tsupport _ ht
    rcases hχ with rfl|hχ
    · exact Or.inr (Or.inl hmem)
    rw [Set.mem_singleton_iff] at hχ
    exact Or.inr (Or.inr (hχ ▸ hmem))
  have hi : (s,y) ∈ S ×ˢ d.surface := ⟨hs',hy⟩
  have he : F (s,y) * h = t := by
    have := hr' y hy
    change Zoom.root d y*t/h/Zoom.root d y*h = t
    field_simp
  exact ⟨(mul_le_mul_of_nonneg_right (hmn hi) hh.le).trans_eq he,
    he.symm.trans_le (mul_le_mul_of_nonneg_right ((hmx hi).trans (le_add_of_nonneg_right
      zero_le_one)) hh.le)⟩

end Corner.Annulus
