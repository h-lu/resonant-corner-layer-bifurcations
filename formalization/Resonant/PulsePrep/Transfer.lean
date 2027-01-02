module
public import Resonant.PulsePrep.Variation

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

lemma product (hh : 0 < h) (hg : h^n * norm₂ d g ≤ 1)
    (hf : norm₂ d f ≤ h^(K+n)) : norm₂ d f * norm₂ d g ≤ h^K := by
  have hp : 0 ≤ norm₂ d g := Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right hf hp).trans ?_
  rw [Real.rpow_add hh,Real.rpow_natCast,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hg

lemma pair_sub (hd : Geometry d) (hf : ContinuousOn f d.closed) (hψ : ContinuousOn ψ d.closed)
    (hg : ContinuousOn g d.closed) :
    Pairing d f g - Pairing d ψ g = Pairing d (f-ψ) g := by
  have h₁ : IntegrableOn (fun x => f x*g x) d.Ω := Counting.int hd (hf.mul hg)
  have h₂ : IntegrableOn (fun x => ψ x*g x) d.Ω := Counting.int hd (hψ.mul hg)
  simp only [Pairing,Pi.sub_apply,sub_mul,integral_sub h₁ h₂]

lemma Varies.test (hv : Varies d p Ξ) (hd : Geometry d) (hh : Down p.H)
    (hp : ∀ᶠ i in atTop, ContinuousOn (p.Ψ i) d.closed)
    (hg : PolynomialTest d p.H Ψ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ i in atTop, SquareBound
      (fun r => Pairing d ((Ξ i r).ψ 0) (Ψ i) - Pairing d (p.Ψ i) (Ψ i)) ((p.H i)^K) := by
  obtain ⟨n,hn⟩ := hg
  filter_upwards [hv (K+n) (by positivity),hp,hn] with i hi hp hg r hr
  obtain ⟨h₁,h₂,h₃⟩ := hi r hr
  constructor
  · dsimp only
    rw [pair_sub hd h₁ hp hg.1]
    exact (pair_bound hd (h₁.sub hp) hg.1).trans (product (hh.1 i) hg.2 h₂)
  intro u hu
  obtain ⟨w,hw,hb⟩ := h₃ u hu
  have he := (variation_pair hd hw hg.1).sub_const (Pairing d (p.Ψ i) (Ψ i))
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv]
  exact (pair_bound hd (fun _ hx => (hw.1 _ hx).continuousAt.continuousWithinAt) hg.1).trans
    (product (hh.1 i) hg.2 hb)

lemma continuity (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W) (i : ℕ) :
    ContinuousOn (p.Ψ i) d.closed := by
  obtain ⟨_,_,hm⟩ := q.built.2.1.2.1
  exact Counting.cont (hm i).1.1

theorem Stage.transfer (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p d D U A₀ γ p₀ Ξ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ i in atTop, ∀ g ∈ ({p.e i,p.f i} : Set (Field N)), SquareBound
      (fun r => Pairing d ((Ξ i r).ψ 0) (fast (p.H i) g) -
        Pairing d (p.Ψ i) (fast (p.H i) g)) ((p.H i)^K) := by
  obtain ⟨he,hf'⟩ := q.polynomial hv hd hl hu hL hγ
  have h := varies hd q.built.1 hf
  have hp := Eventually.of_forall (f := atTop) (continuity q)
  filter_upwards [h.test hd q.built.1 hp he K hk,h.test hd q.built.1 hp hf' K hk] with i h₁ h₂ g hg
  simp only [mem_insert_iff,mem_singleton_iff] at hg
  rcases hg with rfl|rfl
  · exact h₁
  · exact h₂



lemma recenter {F : Controls → ℝ} (ha : SquareBound (fun r => F r - a) h)
    (hab : |a - b| ≤ C) (hc : h + C ≤ ε) :
    SquareBound (fun r => F r - b) ε := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := ha r hr
  refine ⟨(abs_sub_le (F r) a b).trans ((add_le_add h₁ hab).trans hc),?_⟩
  intro u hu
  obtain ⟨hd,he⟩ := h₂ u hu
  have hh := hd.hasDerivAt.add_const (a-b)
  simp only [sub_add_sub_cancel] at hh
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv]
  exact he.trans ((le_add_of_nonneg_right ((abs_nonneg _).trans hab)).trans hc)

theorem Stage.fast_response (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p d D U A₀ γ p₀ Ξ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound
      (fun r => Pairing d ((Ξ i r).ψ 0) (fast (p.H i) (p.e i)) - d₀) ε := by
  have h := q.direct_response hv hd hl hu hL hγ
  filter_upwards [q.transfer hv hd hl hu hL hγ hf 1 one_pos,
    Metric.tendsto_nhds.mp h _ (half_pos hε),
    q.built.1.2.2.eventually (gt_mem_nhds (half_pos hε))] with i hi ht hh
  rw [Real.dist_eq] at ht
  exact recenter (hi _ (by simp)) ht.le (by rw [Real.rpow_one]; linarith)


end Corner.PulsePrep
