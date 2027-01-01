module
public import Resonant.Branches.Local

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

abbrev FieldsW (N : ℕ) := ℝ × ℝ → Field N

def charts (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ) (K : ℝ)
    (Φ : ℕ → Family N) (Ψ : ℕ → FieldsW N) :=
  fun i => localChart B U (J i) (H i) K (Φ i) (Ψ i)

structure FamilyBounds (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ)
    (L A₀ c K T q β p : ℝ) (Φ : ℕ → Family N) (Ψ : ℕ → FieldsW N) : Prop where
  prepared : Prepared B U H J L A₀ c
  strips : ∀ᶠ i in atTop, Local B U (J i) (H i) L A₀ c K T q β p (Φ i) (Ψ i)
  flat : SeqFlat H (fun i => (charts B U H J K Φ Ψ i).m 0)
  slope : SeqFlat H (fun i => deriv (charts B U H J K Φ Ψ i).m 0)
  scale : ∀ k : ℕ, ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (H i)^p →
    |iteratedDeriv k (charts B U H J K Φ Ψ i).s t| ≤ C*(H i)^(-C)

theorem families (hp : Prepared B U H J L A₀ c)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) :
    ∀ᶠ K : ℝ in atTop, Controlled B U hp.down J K ∧ Scaled B U hp.down J (4*K) ∧
      ∀ᶠ T : ℝ in atTop, ∀ᶠ β : ℝ in atTop, ∀ᶠ p : ℝ in atTop,
        ∃ q Φ Ψ, FamilyBounds B U H J L A₀ c K T q β p Φ Ψ := by
  have hm := initial hp (Mixed.shrinking hp hv hl hu) ScalarModel.principal_unit
  filter_upwards [curved hp hv hl hu 2,hm] with K h hk
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2.2] with T ht
  filter_upwards [ht] with β hb
  obtain ⟨q,hs,hg⟩ := hb.exists
  let P i := fun F W => Curved B U (H i) (J i) L A₀ c K T q β (H i^(2:ℝ)) F W
  have hchoose (i : ℕ) : ∃ F W, (∃ F W, P i F W) → P i F W := by
    by_cases hh : ∃ F W, P i F W
    · obtain ⟨F,W,h⟩ := hh
      exact ⟨F,W,fun _ => h⟩
    exact ⟨0,0,fun he => (hh he).elim⟩
  choose Φ Ψ hΦ using hchoose
  filter_upwards [eventually_gt_atTop q] with p hq
  have hi := shorter hp.down hq
  refine ⟨q,Φ,Ψ,hp,?_,h.1.minimum_flat,h.2.2.1,?_⟩
  · have hn := tiny (m := measured B U H J K ScalarModel.unitValue)
      hp.down hp.pos hk.1 hk.2 p
    have hr := tiny (m := fun j => minimumG B U (J j) (H j) (H j^K))
      hp.down hp.pos h.1.minimum_flat h.2.2.1 p
    filter_upwards [hg,hi,hr,hn,size hp.down hp.pos] with i hg hi hr hn hz
    rw [measured_unit B U H J K i (Φ i) (Ψ i)] at hn
    exact ⟨hΦ i hg,hz,hi,hr,hn⟩
  intro k
  obtain ⟨C,hC,he⟩ := hs k
  exact ⟨C,hC,(he.and hi).mono fun _ hx t ht => hx.1 t (ht.trans hx.2.le)⟩
end Corner.Turning
