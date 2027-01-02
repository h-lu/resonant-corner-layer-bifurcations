module
public import Resonant.Zoom.Profile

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



lemma short_scaled (hh : Tendsto h l (𝓝[>] 0)) (hs : Tendsto r l (𝓝 s)) :
    ∀ᶠ i in l, |h i*r i| ≤ Real.sqrt (h i) := by
  have ht : Tendsto (fun i => h i*(r i)^2) l (𝓝 0) := by
    simpa using (hh.mono_right nhdsWithin_le_nhds).mul (hs.pow 2)
  filter_upwards [hh.eventually (eventually_mem_nhdsWithin),
    ht.eventually (Iio_mem_nhds zero_lt_one)] with i hi hb
  have hp : 0 < h i := hi
  rw [Real.le_sqrt (abs_nonneg _) hp.le,sq_abs,mul_pow,pow_two (h i),mul_assoc]
  exact mul_le_of_le_one_right hp.le (le_of_lt hb)

lemma View.reference_at (V : View l d a h y)
    (hR : Reference v d D' R) (ht : Tendsto r l (𝓝 s)) :
    Tendsto (fun i => ((R (h i)-d.p) (d.atR (a i) (h i*r i)))/h i) l (𝓝 (W₀ v d D' y s)) := by
  obtain ⟨W,hW⟩ := hR.2.2.2.1
  obtain ⟨C,hc,hC⟩ := hW.2.2.2 0 0 0 0
  have hw : Tendsto (fun i => W 0 (a i) (r i)) l (𝓝 (W₀ v d D' y s)) := by
    rw [← hW.1 y V.base s]
    exact (hW.2.1 0 y V.base s).continuousAt.tendsto.comp (V.tend.prodMk_nhds ht)
  have hk : Tendsto (fun i => C*h i*(1+(r i)^2)) l (𝓝 0) := by
    simpa using (V.zero.const_mul C).mul ((ht.pow 2).const_add 1)
  let g := fun i => ((R (h i)-d.p) (d.atR (a i) (h i*r i)))/h i
  have he : Tendsto (fun i => 2*(g i-W 0 (a i) (r i))) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hk
    filter_upwards [V.center,V.small.eventually hC,short_scaled V.small ht] with i hi ha hh
    have hb := ha _ hi _ hh
    rw [sub_zero,Real.norm_eq_abs]
    have heq : 2*(g i-W 0 (a i) (r i)) = jetError d R W 0 (h i) (a i) (r i) := by
      simp [jetError,Z,g]; ring
    rw [heq]
    simpa only [covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,Finset.univ_unique,
      Finset.sum_singleton,Real.sqrt_sq_eq_abs,Nat.zero_add,pow_one,Real.sq_sqrt (by positivity :
        (0:ℝ) ≤ 1+(r i)^2)] using hb
  have hh := (he.div_const 2).add hw
  exact (show Tendsto g l (𝓝 (W₀ v d D' y s)) by
    rw [zero_div,zero_add] at hh
    apply hh.congr'
    exact Eventually.of_forall fun i => by ring)

lemma View.reference_trace (V : View U d a h y) (hd : Geometry d)
    (hR : Reference v d D' R) (hJ : BoundedJets U (state d a h (R ∘ h))) (s : ℝ) :
    trace (d.normal y) (limF U (state d a h (R ∘ h))) s = W₀ v d D' y s := by
  have ht := V.reference_at hR (tendsto_const_nhds (x := s))
  refine tendsto_nhds_unique (hJ.tend tendsto_id ((V.normal hd).const_smul s))
    (ht.congr' (Eventually.of_forall fun i => ?_))
  simp [state,sample,zoom,Data.atR,mul_smul,div_eq_inv_mul]

end Corner.Zoom

