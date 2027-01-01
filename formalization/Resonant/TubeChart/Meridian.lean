module
public import Resonant.TubeChart.Plane

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


lemma shift_inj {V : Type} {L : ℝ → V} (hp : Function.Periodic L period)
    (hi : InjOn L (Ico 0 period)) (a : ℝ) : InjOn L (Ico a (a + period)) := by
  have h := Meridian.positive
  have ht (t : ℝ) : L (toIcoMod h 0 t) = L t := hp.sub_zsmul_eq _
  have he (t : ℝ) (hh : t ∈ Ico a (a+period)) : toIcoMod h a t = t :=
    (toIcoMod_eq_iff h).mpr ⟨hh,0,by simp⟩
  intro s hs t ht' hst
  have heq : toIcoMod h 0 s = toIcoMod h 0 t :=
    hi (toIcoMod_mem_Ico' h _) (toIcoMod_mem_Ico' h _) (by rw [ht,ht,hst])
  exact (he s hs).symm.trans (((toIcoMod_eq_toIcoMod h).mpr
    ((toIcoMod_eq_toIcoMod h).mp heq)).trans (he t ht'))

def Placed (M : Cylinder) (g : Placement) (x φ : ℝ) := g (rev M x φ)

structure Revolved (f : Revolution) (ρ : ℝ) (M : Cylinder) : Prop extends Profile M where
  toroidal : M.toroidal = true
  major : ∀ t, M.a t = M.γ t 0
  unique : InjOn M.γ (Ico 0 period)
  onto : ∀ t, ∃ x, M.γ x = f.γ ρ t
  source : ∀ x, ∃ t, M.γ x = f.γ ρ t ∧ M.n x = f.normal ρ t ∧
    f.qjet 1 ρ t = 1/(M.a x)^3

theorem revolve (hf : TorusFamily f) (hρ : ρ ∈ f.I) (hm : TorusModel ν f ρ M) :
    Revolved f ρ M := by
  obtain ⟨hs,ht,_,ha,⟨y,hy,hp,hγ,hn⟩,_⟩ := hm
  obtain ⟨⟨hi,_,⟨Ω,hΩ,he,hu⟩,_⟩,hq⟩ := hf.2.2.2.2.2.2 _ hρ
  have H := Strip.frame hs
  have hper := (hf.2.2.2.1 ρ hρ).1
  have hm : ∀ t, M.γ t ∈ frontier Ω := by
    intro t
    rw [he,hγ]
    exact mem_range_self _
  have hnormal (t) := boundary_inner hΩ.1 (H.ga.differentiable (by simp) t).hasDerivAt hm
    (show Outward Ω (M.γ t) (M.n t) by rw [hγ,hn]; exact hu _)
  refine ⟨⟨H,fun t => (hnormal t).1,fun t => (hnormal t).2⟩,ht,ha,?_,?_,?_⟩
  · have hmono := strictMono_of_deriv_pos fun x => (hp x).1
    have hmem (x) (hx : x ∈ Ico 0 period) : y x ∈ Ico (y 0) (y 0 + period) := by
      refine ⟨hmono.monotone hx.1,?_⟩
      rw [← (hp 0).2,zero_add]
      exact hmono hx.2
    rw [hγ]
    exact fun x hx z hz he => hmono.injective
      (shift_inj hper hi (y 0) (hmem _ hx) (hmem _ hz) he)
  · intro t
    obtain ⟨s,hs,ht⟩ := hper.exists_mem_Ico Meridian.positive t (y 0)
    have hv : s ∈ Icc (y 0) (y period) := by
      rw [show y period = y 0 + period by simpa using (hp 0).2]
      exact Ico_subset_Icc_self hs
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc Meridian.positive.le hy.continuous.continuousOn hv
    exact ⟨x,by rw [hγ,Function.comp_apply,hx,ht]⟩
  · intro x
    refine ⟨y x,by rw [hγ]; rfl,by rw [hn]; rfl,?_⟩
    rw [ha,hγ]
    exact (hq _).2.1


end Corner.TubeChart
