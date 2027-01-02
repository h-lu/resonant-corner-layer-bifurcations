module
public import Resonant.ShapeTrace.Estimate

@[expose] public noncomputable section
namespace Corner.ShapeTrace
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside
variable {N j k i l : ℕ} {d : Data N} {v : Normal} {D : Set (E N)}
    {f g : Field N} {x y e : E N} {U V : Family N} {A : Coeff N} {γ : ℝ → E N}
    {a b s t h r C : ℝ}

lemma vanishes.add {f g : Line} (hf : vanishes j f) (hg : vanishes j g) :
    vanishes j (fun h => f h + g h) := by
  simpa only [vanishes,add_div,add_zero] using (show Tendsto _ _ _ from Tendsto.add hf hg)

lemma vanishes.congr {f g : Line} (hf : vanishes j f) (he : ∀ᶠ h in 𝓝[>] (0:ℝ), f h = g h) :
    vanishes j g := hf.congr' (he.mono fun _ hi => by rw [hi])

lemma expand (hf : ContDiffAt ℝ ∞ f y) (hn : ContDiffAt ℝ ∞ d.normal y) (w : Fin k → E N) :
    cov d f k y w = ∑ I : Fin k → Fin N, (∏ a, w a (I a)) *
      cov d f k y (fun a => NormalODE.axis (I a)) := by
  have hu := (NormalODE.frame d f k y).map_sum (α := fun _ => Fin N)
    (fun a b => w a b • NormalODE.axis b)
  simp only [NormalODE.decompose] at hu
  simp_rw [NormalODE.frame_cov _ (hn.of_le (by simp)) (hf.of_le (by simp))]
  rw [hu]
  apply Finset.sum_congr rfl
  intro I _
  exact (NormalODE.frame d f k y).map_smul_univ (fun a => w a (I a)) _

lemma directional (hd : Geometry d) (hu : Reference v d D U) (hA : Expansion v d D U A)
    (hy : y ∈ d.surface) (j : ℕ) (s : ℝ) (w : Fin k → E N) :
    vanishes j (fun h => cov d (theta d U A j s h) k y w) := by
  let q := fun I : Fin k → Fin N => ∏ a, w a (I a)
  have hh (I : Fin k → Fin N) :
      Tendsto (fun h => q I * (cov d (theta d U A j s h) k y
        (fun a => NormalODE.axis (I a)) / h^j)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he := value hA hy j 0 k s I
    simp only [vanishes,iteratedDeriv_zero] at he
    have hh := he.const_mul (q I)
    rw [mul_zero] at hh
    exact hh
  have ht := tendsto_finsetSum Finset.univ fun I _ => hh I
  rw [Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [smooth hd hu hA j s] with h hs
  rw [expand (hs _ hy) (Zoom.normal_inf hd hy),Finset.sum_div]
  simp only [q,mul_div_assoc]

namespace Curve
variable (H : Curve d γ)
include H

lemma first_limit (hd : Geometry d) (hu : Reference v d D U) (hA : Expansion v d D U A)
    (j : ℕ) (s x : ℝ) :
    vanishes j (fun h => deriv (theta d U A j s h ∘ γ) x) := by
  refine (directional hd hu hA (H.on x) j s (fun _ : Fin 1 => deriv γ x)).congr ?_
  filter_upwards [ShapeTrace.smooth hd hu hA j s] with h hh
  rw [(H.first hd (hh _ (H.on x))).deriv,tangent_apply]
  rfl

lemma second_limit (hd : Geometry d) (hu : Reference v d D U) (hA : Expansion v d D U A)
    (j : ℕ) (s x : ℝ) :
    vanishes j (fun h => iteratedDeriv 2 (theta d U A j s h ∘ γ) x) := by
  refine ((directional hd hu hA (H.on x) j s (fun _ : Fin 2 => deriv γ x)).add
    (directional hd hu hA (H.on x) j s (fun _ : Fin 1 => deriv (deriv γ) x))).congr ?_
  exact (ShapeTrace.smooth hd hu hA j s).mono fun _ hh => (H.second hd hh x).symm
end Curve

end Corner.ShapeTrace
