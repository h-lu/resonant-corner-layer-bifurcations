module
public import Resonant.Zoom.ExcessLimit

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma normalized_peak (hd : Geometry d) (hf : ClassicalField d f) (hx : x ∈ d.closed)
    (hp : 0 < s) (hc : 0 < C) (he : C*s < |f x|) :
    ∃ c > 0, c*s ≤ C⁻¹ ∧ ∃ b ∈ d.closed, |c*f b| = 1 ∧ ∀ z ∈ d.closed, |c*f z| ≤ 1 := by
  obtain ⟨z,hz,hm⟩ := hd.compact.exists_isMaxOn ⟨x,hx⟩ (Nonlinear.classical_cont hf).abs
  have h : C*s < |f z| := he.trans_le (hm hx)
  have h0 := (mul_pos hc hp).trans h
  refine ⟨|f z|⁻¹,inv_pos.mpr h0,?_,z,hz,?_,fun y hy => ?_⟩
  · rw [← div_eq_inv_mul,← one_div,div_le_div_iff₀ h0 hc,one_mul,mul_comm]
    exact h.le
  · rw [abs_mul,abs_of_pos (inv_pos.mpr h0),inv_mul_cancel₀ h0.ne']
  · rw [abs_mul,abs_of_pos (inv_pos.mpr h0),← div_eq_inv_mul,div_le_one h0]
    exact hm hy

lemma rate (hd : Geometry d) (hv : Calibrated v) (hD : Label d D') (hR : Reference v d D' R)
    (B : ℝ) (ho : Orders M θ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, Member d B M θ h u → ProfileSign d D' u →
      SupLE d (u-R h) (C*h^(1+m₀ M θ)) := by
  by_contra! hfail
  have bad (n : ℕ) :
      ∃ t ∈ Ioo (0:ℝ) ((n:ℝ)+1)⁻¹, ∃ f, Member d B M θ t f ∧ ProfileSign d D' f ∧
        ∃ c > 0, c*t^(1+m₀ M θ) ≤ ((n:ℝ)+1)⁻¹ ∧
        ∃ b ∈ d.closed, |c*(f-R t) b| = 1 ∧ ∀ z ∈ d.closed, |c*(f-R t) z| ≤ 1 := by
    have hc : 0 < (n:ℝ)+1 := by positivity
    obtain ⟨t,⟨f,hf,hs,he⟩,hr,ht⟩ := ((hfail _ hc).and_eventually
      ((smoothN hR.1).and (eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds (inv_pos.mpr hc))))).exists
    refine ⟨t,⟨hf.1.1,ht⟩,f,hf,hs,?_⟩
    unfold SupLE at he
    push Not at he
    obtain ⟨x,hx,hx'⟩ := he
    exact normalized_peak hd (Nonlinear.sub_classical hf.1.2.1 hr.1) hx
      (Real.rpow_pos_of_pos hf.1.1 _) hc hx'
  choose h hh A hm hs c hc hr b hb he hmax using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have h0 : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) U (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop.mono_left hu
  have H : Excess U d D' R B M θ h c A b := by
    refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => (hh i).1⟩,
      Eventually.of_forall hm,Eventually.of_forall hs,Eventually.of_forall hc,
      Eventually.of_forall fun i => ⟨hb i,he i,hmax i⟩,?_⟩
    · exact squeeze_zero (fun i => (hh i).1.le) (fun i => (hh i).2.le) h0
    · exact squeeze_zero (fun i => mul_nonneg (hc i).le (Real.rpow_nonneg (hh i).1.le _)) hr h0
  exact no_excess H hd hv hD hR ho



lemma automatic {P : Set (E N) → Family N} (hd : Geometry d) (hv : Calibrated v)
    (hR : References v d P) (B : ℝ) (ho : Orders M θ) : Automatic d P B M θ := by
  let L := {D : Set (E N) // Label d D}
  let : Finite L := (labels_finite hd).to_subtype
  let : Nonempty L := ⟨⟨∅,empty_subset _,fun _ h => False.elim h⟩⟩
  choose c hc ht using fun D : L => rate hd hv D.2 (hR D D.2) B ho
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨C,(hc (Classical.arbitrary L)).trans_le (hC _),?_⟩
  filter_upwards [recover_label hd B ho,eventually_all.mpr ht] with t hl hb u hm
  refine ⟨hl u hm,fun D hD hs x hx => ?_⟩
  exact (hb ⟨D,hD⟩ u hm hs x hx).trans (mul_le_mul_of_nonneg_right (hC _)
    (Real.rpow_nonneg hm.1.1.le _))

end Corner.Zoom

