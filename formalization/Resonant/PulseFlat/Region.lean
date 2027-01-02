module
public import Resonant.PulseFlat.Line

@[expose] public noncomputable section
namespace Corner.PulseFlat
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}

def slab (d : Data N) (r : ℝ) := d.tube d.surface (Icc 0 r)

lemma slab_compact (hd : Geometry d) (r : ℝ) : IsCompact (slab d r) := by
  have he : slab d r = (fun z : E N × ℝ => d.atR z.1 z.2) '' (d.surface ×ˢ Icc 0 r) := by
    ext x
    constructor
    · rintro ⟨y,hy,t,ht,rfl⟩
      exact ⟨(y,t),⟨hy,ht⟩,rfl⟩
    rintro ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
    exact ⟨y,hy,t,ht,rfl⟩
  rw [he]
  exact (hd.surface_compact.prod isCompact_Icc).image_of_continuousOn fun z hz =>
    (atR_smooth hd hz.1 z.2).continuousAt.continuousWithinAt

lemma slab_strip (hd : Geometry d) (hr : r < d.r₀) : slab d r ⊆ d.strip := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact ⟨y,hy,t,⟨(neg_neg_of_pos hd.tube.1).trans_le ht.1,ht.2.trans_lt hr⟩,rfl⟩

lemma slab_zone (hd : Geometry d) (hr : r < d.r₀) (T : Collar d) : Zone T (slab d r) := by
  refine ⟨slab_compact hd _,?_,?_⟩
  · rintro _ ⟨y,hy,t,ht,rfl⟩
    exact at_band hd T hy (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hr.le)
  rintro _ ⟨y,hy,t,ht,rfl⟩
  rw [(T.inverse _ hy _ (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (hr.trans T.radius))).1]
  exact ht.1

lemma slab_sub (hl : Label d D) (r : ℝ) : d.tube D (Ioo 0 r) ⊆ slab d r := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact ⟨y,hl.1 hy,t,⟨ht.1.le,ht.2.le⟩,rfl⟩

structure Increments (d : Data N) (K : Set (E N)) (P : ι → Field N) : Prop extends Flat d P where
  support : ∀ e, EqOn (P e) 0 (d.closed \ K)
  neumann : ∀ e, Neumann d (P e)

lemma Increments.scale (hp : Increments d K P) (a : ℝ) :
    Increments d K (fun e => a • P e) := by
  have he (e : ι) (x : E N) (hx : x ∈ d.closed) (j : ℕ) :
      iteratedFDeriv ℝ j (a • P e) x = a • iteratedFDeriv ℝ j (P e) x :=
    iteratedFDeriv_const_smul_apply ((hp.reg e _ hx).of_le (by simp))
  refine ⟨⟨fun e x hx => contDiffAt_const.smul (hp.reg e x hx),?_,?_⟩,?_,?_⟩
  · intro e y hy j
    rw [he e y hy.1,hp.vanish e y hy,smul_zero]
  · intro j
    obtain ⟨C,hC,hb⟩ := hp.bound j
    refine ⟨|a| * C+1,by positivity,fun e x hx => ?_⟩
    rw [he e x hx,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hb e x hx) (abs_nonneg a)).trans
      (le_add_of_nonneg_right zero_le_one)
  · intro e x hx
    simp only [Pi.smul_apply,hp.support e hx,Pi.zero_apply,smul_zero]
  intro e x hx ν hn
  rw [fderiv_const_smul_field,Pi.smul_apply,smul_apply,hp.neumann e x hx ν hn,smul_zero]


end Corner.PulseFlat
