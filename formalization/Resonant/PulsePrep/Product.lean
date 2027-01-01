module
public import Resonant.PulsePrep.Split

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
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}
variable {Φ Ψ₀ : Controls → Field N} {Z₁ : ℝ → Field N} {R₀ S₀ : Controls → ℝ}

lemma cont (hf : Smooth d.closed f) : ContinuousOn f d.closed :=
  fun _ hx => (hf _ hx).continuousAt.continuousWithinAt

lemma general_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {f g : ℝ → E} {a b : E}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => B (f t) (g t)) (B a (g 0) + B (f 0) b) 0 :=
  (B.hasFDerivAt.comp_hasDerivAt 0 hf).clm_apply hg

lemma variations_pair (hd : Geometry d) (hf : FieldVariation d d.closed Z₀ f)
    (hg : FieldVariation d d.closed Z₁ g) :
    HasDerivAt (fun t => Pairing d (Z₀ t) (Z₁ t))
      (Pairing d f (Z₁ 0) + Pairing d (Z₀ 0) g) 0 := by
  let : CompactSpace (↥d.closed) := isCompact_iff_compactSpace.mp hd.compact
  let B₀ : Base N := ⟨d,hd⟩
  have he := general_product (E := X B₀) (pair B₀) (variation B₀ hf) (variation B₀ hg)
  have hb {u v : Field N} (hu : Smooth d.closed u) (hv : Smooth d.closed v) :
      pair B₀ (sample B₀ u) (sample B₀ v) = Pairing d u v :=
    pair_rep (read_sample B₀ (cont hu)) (read_sample B₀ (cont hv))
  simp only [hb hf.1 hg.2.2.1.self_of_nhds,
    hb hf.2.2.1.self_of_nhds hg.1] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hf.2.2.1,hg.2.2.1] with t ht hu
  exact (hb ht hu).symm

def L2Box (d : Data N) (Φ : Controls → Field N) (C : ℝ) :=
  ∀ r, Box r → ContinuousOn (Φ r) d.closed ∧ norm₂ d (Φ r) ≤ C ∧
    ∀ u, Box u → ∃ w, FieldVariation d d.closed (fun t => Φ (move r u t)) w ∧
      norm₂ d w ≤ C

lemma L2Box.of_jet (hd : Geometry d) (ha : 0 ≤ a) (hΦ : SquareJet d Φ 0 a) :
    L2Box d Φ (a*Real.sqrt (volume.real d.Ω)) := by
  simp only [SquareJet,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hΦ
  intro r hr
  obtain ⟨hs,hb,hv⟩ := hΦ r hr
  refine ⟨cont hs,volume_bound hd ha hb,fun u hu => ?_⟩
  obtain ⟨w,hw,hb'⟩ := hv u hu
  exact ⟨w,hw,volume_bound hd ha hb'⟩

lemma L2Box.pairing (hd : Geometry d) (hΦ : L2Box d Φ a) (hΨ : L2Box d Ψ₀ b) :
    SquareBound (fun r => Pairing d (Φ r) (Ψ₀ r)) (2*(a*b)) := by
  have bound {f g : Field N} (hf : ContinuousOn f d.closed) (hg : ContinuousOn g d.closed)
      (h₁ : norm₂ d f ≤ a) (h₂ : norm₂ d g ≤ b) : |Pairing d f g| ≤ a*b :=
    (pair_bound hd hf hg).trans (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans h₁))
  intro r hr
  obtain ⟨hf,h₁,hf'⟩ := hΦ r hr
  obtain ⟨hg,h₂,hg'⟩ := hΨ r hr
  have hb := bound hf hg h₁ h₂
  refine ⟨hb.trans (by linarith [abs_nonneg (Pairing d (Φ r) (Ψ₀ r))]),fun u hu => ?_⟩
  obtain ⟨f,hv,h₃⟩ := hf' u hu
  obtain ⟨g,hw,h₄⟩ := hg' u hu
  have he := variations_pair hd hv hw
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv,move_zero,two_mul]
  exact (abs_add_le ..).trans (add_le_add (bound (cont hv.1) hg h₃ h₂)
    (bound hf (cont hw.1) h₁ h₄))



theorem normalized (hd : Geometry d) (hh : Down p.H) (hf : Freeze v p d D U A₀ γ p₀ Ξ) :
    ∀ᶠ i in atTop, L2Box d (fun r => (Ξ i r).ψ 0) 1 := by
  obtain ⟨_,_,hm⟩ := hf.2.2.1
  filter_upwards [hm,varies hd hh hf 1 one_pos,hh.2.2.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hv he r hr
  obtain ⟨hc,_,hd'⟩ := hv r hr
  have hpos := hh.1 i
  have hu := ((hi.2 r hr).2.2.2.2 0 (by rw [abs_zero]; positivity)).1.2.2.1
  have hp : Pairing d ((Ξ i r).ψ 0) ((Ξ i r).ψ 0) = 1 := hu.2.1
  refine ⟨hc,by dsimp only; rw [norm₂,hp,Real.sqrt_one],fun u hu => ?_⟩
  obtain ⟨w,hw,hb⟩ := hd' u hu
  rw [Real.rpow_one] at hb
  exact ⟨w,hw,hb.trans (le_of_lt he)⟩


end Corner.PulsePrep
