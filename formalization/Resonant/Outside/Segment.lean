module
public import Resonant.Outside.Control
public import Resonant.Outside.Estimates

/-! Compactness in the rescaled path parameter makes the local
geometric estimates uniform on the whole segment. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {f : Field N} {e a : E N} {k : ℕ}
namespace Collar
variable (T : Collar d)
variable {δ L t s : ℝ}

def path (T : Collar d) (x e : E N) (s : ℝ) := (x + s • e,T.ρ x)
def curve (T : Collar d) (x e : E N) := T.X ∘ T.path x e
def foot (T : Collar d) (x e : E N) (s : ℝ) := T.π (x + s • e)

structure Segment (T : Collar d) (e : E N) (δ L h : ℝ) (x : E N) : Prop where
  start : T.curve x e 0 = x
  unit : ‖e‖ = 1
  control : ∀ s ∈ Icc 0 (L*h), T.Control e δ h (T.path x e s)

lemma full_segment (hd : Geometry d) (hy : y ∈ d.surface) (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ z in 𝓝 ((0:ℝ),y), 0 < z.1 → ∃ e, T.Segment e δ L z.1 z.2 := by
  obtain ⟨e,hn,he,ht⟩ := T.unit_tangent hd hy
  have hρ := (T.reg_base hd hy).1.continuousAt
  have hlim (t : ℝ) : Tendsto
      (fun p : (ℝ × E N) × ℝ => (T.path p.1.2 e (p.2*p.1.1),p.1.1))
      (𝓝 (((0:ℝ),y),t)) (𝓝 ((y,(0:ℝ)),(0:ℝ))) := by
    have hz : Tendsto (fun p : (ℝ × E N) × ℝ => p) (𝓝 (((0:ℝ),y),t))
        (𝓝 (((0:ℝ),y),t)) := tendsto_id
    have hx := hz.fst_nhds.snd_nhds
    have hh := hz.fst_nhds.fst_nhds
    have ha : Tendsto (fun p : (ℝ × E N) × ℝ => p.1.2 + (p.2*p.1.1) • e)
        (𝓝 (((0:ℝ),y),t)) (𝓝 y) := by
      simpa using hx.add ((hz.snd_nhds.mul hh).smul (tendsto_const_nhds (x := e)))
    have hr := hρ.tendsto.comp hx
    rw [(T.base hd hy).1] at hr
    exact (ha.prodMk_nhds hr).prodMk_nhds hh
  have hall : ∀ᶠ z in 𝓝 ((0:ℝ),y), ∀ t ∈ Icc 0 L,
      T.Control e δ z.1 (T.path z.2 e (t*z.1)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact (hlim t).eventually (T.local_control hd hy hδ hn he ht)
  have hb : ∀ᶠ z in 𝓝 ((0:ℝ),y), infDist z.2 d.surface < T.R :=
    (show Tendsto Prod.snd (𝓝 ((0:ℝ),y)) (𝓝 y) from continuousAt_snd).eventually (T.near hd hy)
  filter_upwards [hall,hb] with z hz hbase
  intro hp
  refine ⟨e,?_,hn,?_⟩
  · simpa [curve,path,X] using (T.local_info _ hbase).2.2.2.2.1.symm
  · intro s hs
    have h := hz (s/z.1) ⟨div_nonneg hs.1 hp.le,(div_le_iff₀ hp).mpr hs.2⟩
    rwa [div_mul_cancel₀ _ hp.ne'] at h

lemma line_deriv (x e : E N) (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • e) e s := by
  simpa using ((hasDerivAt_id' s).smul_const e).const_add x

lemma path_deriv (x e : E N) (s : ℝ) : HasDerivAt (T.path x e) (e,0) s :=
  (line_deriv x e s).prodMk (hasDerivAt_const s (T.ρ x))

end Collar
end Corner.Outside
