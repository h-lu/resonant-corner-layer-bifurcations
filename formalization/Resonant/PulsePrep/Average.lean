module
public import Resonant.PulsePrep.Profile

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}

lemma Matches.sub (hs : Matches d D F ρ C h f) (hh : 0 < h) (b : ℝ) :
    Matches d D (fun t => F t-b) ρ (C+|b|) h (fun x => f x-b) := by
  refine ⟨hs.1.sub continuousOn_const,fun x hx => (abs_sub ..).trans
    (add_le_add (hs.2.1 _ hx) le_rfl),?_⟩
  intro y hy t ht
  rw [sub_sub_sub_cancel_right]
  exact (hs.2.2 _ hy _ ht).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (abs_nonneg _)) hh.le)

lemma integral (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hm : Mode d h (U h) s ψ)
    (ha : ∀ y ∈ d.surface, 1/2 ≤ amount v d χ h y) (hb : Scales d B)
    (hρ : ρ ∈ Ioo 0 d.r₀) (hs : Matches d D F ρ C h f) (hF : ∀ t, |F t| ≤ C)
    (hi : Integrable (fun t => F t * v.φ t^2)) (hz : (∫ t, F t * v.φ t^2) = 0)
    (he : Pairing d (rest T D v χ h ψ) (rest T D v χ h ψ) ≤ L*h^2) :
    |meanSq d f ψ| ≤ (C*(2+L) + 2*Major.cost v (bound B C a ρ))*h := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hF 0)
  have hg := bound_major hb.pos hC hc.pos hρ.1
  have hf := compressed_cont hv hd hl hc.cut hh hm.1
  have ht := (contracted hv hd T hl hc.cut hh hm.1).trans_eq hm.2.1
  have hj := diagonal_eq hv hd T hl hc.cut hh
    (fun _ hy => compressed_reg hv hd hc.cut (hl.1 hy) hh hm.1) hs.1
  have hv' := replace hv hd T hl hc.cut hh hm hs.1 hC hs.2.1 he
  rw [add_mul]
  have htr (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa using abs_sub_le x y 0
  refine (htr _ _).trans (add_le_add hv' ?_)
  rw [meanSq,Compression.project,hj.2]
  exact average_test hd hl hf ht (mul_nonneg (mul_nonneg (by norm_num) (hg.nonneg v)) hh.le)
    (fun y hy => avg hv hd (hl.1 hy) hc hh (ha _ (hl.1 hy)) hs.1 hg hi hz
      (hs.control hd hl hy hc hh hρ hb hF))

theorem uniform (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hρ : ρ ∈ Ioo 0 d.r₀)
    (hm : Mean v F b) (hF : ∀ t, |F t| ≤ C) :
    ∃ c > 0, ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Matches d D F ρ C h f →
      ∀ s, |s| ≤ c → ∀ ψ, Mode d h (U h) s ψ → |meanSq d f ψ - b| ≤ K*h := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨χ,a,hc,c,hc',L,hL,he⟩ := SliceForm.remainder hv hd T hl hu
  obtain ⟨B,hb⟩ := scales hd
  let R := C+|b|
  have h₀ : ∀ t, |F t - b| ≤ R := fun t => (abs_sub ..).trans (add_le_add (hF t) le_rfl)
  obtain ⟨hi,hz⟩ := hm.centered hv hF
  let K := R*(2+L) + 2*Major.cost v (bound B R a ρ)
  refine ⟨c,hc',max 1 K,lt_max_of_lt_left one_pos,?_⟩
  filter_upwards [self_mem_nhdsWithin,uniform_amount hv hd hc,he] with h hh ha he f hf s hs ψ hψ
  have hh' : 0 < h := hh
  rw [← center hd hψ hf.1]
  exact (integral hv hd T hl hc hh' hψ ha hb hρ (hf.sub hh' b) h₀ hi hz (he _ hs _ hψ)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hh'.le)


end Corner.PulsePrep
