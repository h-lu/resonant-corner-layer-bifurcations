module
public import Resonant.Zoom.Bend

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



lemma View.offset_norm (V : View U d a h y) (hd : Geometry d) (hr : Tendsto r U (𝓝 s))
    (hc : ∀ᶠ i in U, 0 < c i)
    (hA : BoundedJets U (sample (fun i => d.atR (a i) (r i)) h c A)) (n : ℕ) :
    Limited U (fun i => h i^n * c i * covNorm d (restrict d (A i) (r i)) n (a i)) := by
  obtain ⟨f,hf⟩ := V.offset_jet hd hr hA
  have hp := projecting hd V.tend V.zero (tendsto_const_nhds (x := (0:E N))) V.base
    (by simpa using V.center)
  let T := Fin n → Fin N
  let v := fun I : T => fun j => standard (I j)
  let g := fun I => ten (fun w => project d y w.2) f n (0,v I)
  let u := fun i I => h i^n*c i*cov d (restrict d (A i) (r i)) n (a i) (v I)
  have ht (I : T) : Tendsto (fun i => u i I) U (𝓝 (g I)) := by
    apply (ten_germ tendsto_const_nhds hp hf (tendsto_const_nhds (x := v I)) 0).val.congr'
    exact Eventually.of_forall fun i => by
      unfold u restrict
      simpa only [smul_zero,add_zero,zoom] using ten_zoom d (a i) 0 (h i) (c i)
        (fun w => A i (d.atR w (r i))) n (v I)
  have hm := (tendsto_finsetSum (Finset.univ : Finset T) fun I _ => (ht I).pow 2).sqrt
  apply limited (s := Real.sqrt (∑ I : T, (g I)^2))
  apply hm.congr'
  filter_upwards [V.pos,hc] with i hi hc
  simp only [u,mul_pow,← Finset.mul_sum]
  rw [← mul_pow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rfl

lemma tube_window (hd : Geometry d) (hh : Tendsto h l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 y))
    (hy : y ∈ d.surface) (hr : Tendsto r l (𝓝 s)) (hs : |s| ≤ d.r₀) :
    Window l d (fun i => d.atR (a i) (r i)) h := by
  obtain ⟨T⟩ := collar hd
  have hi : d.atR y s ∈ d.Ω :=
    (T.local_info _ ((infDist_le_dist_of_mem hy).trans_lt (by
      rw [tube_distance hd hy]; exact hs.trans_lt T.radius))).1
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hd.isOpen.mem_nhds hi)
  have hu : Tendsto (fun i => d.atR (a i) (r i)) l (𝓝 (d.atR y s)) :=
    ha.add (hr.smul ((normal_inf hd hy).continuousAt.tendsto.comp ha))
  refine ⟨hd,hh,fun L => ?_⟩
  have ht : Tendsto (fun i => ‖h i‖ * L + dist (d.atR (a i) (r i)) (d.atR y s)) l (𝓝 0) := by
    simpa using ((hh.mono_right nhdsWithin_le_nhds).norm.mul_const L).add (hu.dist (tendsto_const_nhds (x := d.atR y s)))
  filter_upwards [ht.eventually (Iio_mem_nhds hδ)] with i hi x hx
  apply hb
  rw [mem_ball]
  refine (dist_triangle _ (d.atR (a i) (r i)) _).trans_lt (lt_of_le_of_lt ?_ hi)
  rw [dist_eq_norm (d.atR _ _ + _),add_sub_cancel_left,norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) le_rfl

lemma factor_cancel (hp : 0 < ρ) (hC : 0 < C) (s : ℝ) (n : ℕ) :
    length ρ C ^ n * factor s n ρ C = (ρ ^ (1+s-n))⁻¹ := by
  rw [length,factor,Real.rpow_sub hp,Real.rpow_natCast,mul_pow,inv_pow]
  field_simp


end Corner.Zoom

