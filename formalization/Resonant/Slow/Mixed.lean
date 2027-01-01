module
public import Resonant.Slow.Average

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}
open PulsePrep Folds Reduce
variable {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {Z₀' : ℝ → Field N} {u : Field N}

lemma triple (d : Data N) (g f : Field N) : meanSq d g f = Pairing d f (g*f) := by
  unfold meanSq Pairing
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)

lemma tri_deriv (hd : Geometry d) (hg : ContinuousOn g d.closed)
    (hv : FieldVariation d d.closed Z₀' f) :
    HasDerivAt (fun t => meanSq d g (Z₀' t)) (2 * Pairing d f (g*Z₀' 0)) 0 := by
  let : CompactSpace (↥d.closed) := isCompact_iff_compactSpace.mp hd.compact
  let B₀ : Base N := ⟨d,hd⟩
  let L := Locality.sample B₀ g
  let F := fun h => Locality.sample B₀ (Z₀' h)
  let X₀ := Locality.sample B₀ f
  have ha : HasDerivAt F X₀ 0 := variation B₀ hv
  have h := general_product (E := X B₀) (pair B₀) ha (ha.const_mul L)
  have he (t) (ht : Smooth d.closed (Z₀' t)) : Realizes B₀ (Z₀' t) (F t) :=
    Locality.read_sample B₀ (cont ht)
  have hm (t) (ht : Smooth d.closed (Z₀' t)) : Realizes B₀ (g * Z₀' t) (L * F t) :=
    fun x => by
      rw [Pi.mul_apply,Locality.read_sample B₀ hg x,he t ht x]
      rfl
  have hi : pair B₀ (F 0) (L * X₀) = pair B₀ X₀ (L * F 0) := by
    rw [← pair_mul,Folds.pair_comm]
  rw [hi,← two_mul,pair_rep (Locality.read_sample B₀ (cont hv.1))
    (hm 0 hv.2.2.1.self_of_nhds)] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hv.2.2.1] with t ht
  rw [triple]
  exact (pair_rep (he t ht) (hm t ht)).symm

lemma mass_mul (hd : Geometry d) (hψ : ClassicalField d ψ) (hn : Pairing d ψ ψ = 1)
    (hg : ContinuousOn g d.closed) (hC : 0 ≤ C) (hb : SupLE d g C) :
    norm₂ d (g*ψ) ≤ C := by
  rw [norm₂,Real.sqrt_le_iff]
  refine ⟨hC,?_⟩
  have hi : IntegrableOn (fun x => g x*ψ x*(g x*ψ x)) d.Ω :=
    Counting.int hd ((hg.mul (Counting.cont hψ)).mul (hg.mul (Counting.cont hψ)))
  have hj : IntegrableOn (fun x => C^2*(ψ x*ψ x)) d.Ω :=
    Counting.int hd (continuousOn_const.mul ((Counting.cont hψ).mul (Counting.cont hψ)))
  refine (integral_mono_ae hi hj ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    rw [mul_mul_mul_comm,← sq,← sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hb x (subset_closure hx)) 2) (mul_self_nonneg _)
  rw [integral_const_mul,← Pairing,hn,mul_one]



lemma mode_mean (hd : Geometry d) (hψ : ClassicalField d ψ) (hψ' : Pairing d ψ ψ = 1)
    (hu : ClassicalField d u) (hu' : Pairing d u u = 1)
    (hg : ContinuousOn g d.closed) (hc : 0 ≤ C) (hb : SupLE d g C)
    (hh : 0 < h) (he : norm₂ d (ψ-u) ≤ h) :
    |meanSq d g ψ - meanSq d g u| ≤ 3*C*h := by
  have ht : Pairing d (ψ-u) (ψ-u) ≤ h^2 := (Real.sqrt_le_iff.mp he).2
  have hz := PulsePrep.difference hd hh hψ hu hg hc hb
  rw [hψ',hu'] at hz
  refine hz.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ht (inv_pos.mpr hh).le)) hc).trans_eq ?_)
  rw [sq,inv_mul_cancel_left₀ hh.ne']
  ring

lemma mean_transfer (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hf : Freeze v p d D U A₀ γ p₀ Ξ) (hc : 0 < C) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ i in atTop, ∀ g, ContinuousOn g d.closed → SupLE d g C →
      SquareBound (fun r => meanSq d g ((Ξ i r).ψ 0) - meanSq d g (p.Ψ i)) (3*C*(p.H i)^b) := by
  obtain ⟨_,_,hm⟩ := hf.2.2.1
  obtain ⟨_,_,hp⟩ := q.built.2.1.2.1
  filter_upwards [hm,varies hd q.built.1 hf b hb] with i hi hv g hg hs r hr
  have hh := q.built.1.1 i
  have he := ((hi.2 r hr).2.2.2.2 0 (by rw [abs_zero]; positivity)).1.2.2.1
  have hψ : ClassicalField d ((Ξ i r).ψ 0) := he.1
  have hψ' : Pairing d ((Ξ i r).ψ 0) ((Ξ i r).ψ 0) = 1 := he.2.1
  obtain ⟨_,hd',h₁⟩ := hv r hr
  refine ⟨mode_mean hd hψ hψ' (hp i).1.1 (hp i).1.2.1 hg hc.le hs (by positivity) hd',
    fun u hu => ?_⟩
  obtain ⟨f,hv,hb'⟩ := h₁ u hu
  have h₂ := (tri_deriv hd hg hv).sub_const (meanSq d g (p.Ψ i))
  refine ⟨h₂.differentiableAt,?_⟩
  rw [h₂.deriv,FiniteMean.move_zero,abs_mul,abs_of_pos zero_lt_two]
  have h₃ := mass_mul hd hψ hψ' hg hc.le hs
  have h₄ := (pair_bound hd (cont hv.1) (hg.mul (Counting.cont hψ))).trans
    (mul_le_mul hb' h₃ (Real.sqrt_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left h₄ zero_le_two).trans
    (by nlinarith [mul_pos hc (Real.rpow_pos_of_pos hh b)])


end Corner.Slow
