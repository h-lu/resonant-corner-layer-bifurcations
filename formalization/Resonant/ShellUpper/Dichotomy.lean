module
public import Resonant.ShellUpper.Existence

@[expose] public noncomputable section
namespace Corner.ShellUpper
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Outside MeanZoom
variable {S : Set (Field N)} {D : Set (E N)} {Λ : Refs N} {u w f g : Field N}
  {B C m θ ε : ℝ} {M : ℕ}

def Classified (d : Data N) (B : ℝ) (M : ℕ) (θ h : ℝ) :=
  ∃ w, Corner.Upper d h w ∧ Member d B M θ h w ∧
    ∀ u, Member d B M θ h u → Same d u w ∨ Layer d d.surface B M θ h u

lemma label_cases (ht : IsPreconnected d.surface) (hl : Label d D) :
    D = ∅ ∨ D = d.surface := by
  rcases D.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact Or.inl h
  exact Or.inr (Subset.antisymm hl.1 ((ht.subset_connectedComponentIn (hl.1 hx) Subset.rfl).trans
    (hl.2 x hx)))

lemma same_upper (hu : Corner.Upper d h u) (hw : Corner.Upper d h w) : Same d u w := by
  obtain ⟨a,ha,he⟩ := hu.2.2.1
  exact hw.2.2.2 u hu.1 ⟨a,ha,he.le⟩

lemma tiny (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^(1+m) ≤ c*h := by
  filter_upwards [small_step (div_pos hc hC) hm] with h h₁
  have he := mul_le_mul_of_nonneg_left h₁.2.2.1 hC.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hC.ne'] at he

lemma classify (T : Collection v d S Λ) (hv : Calibrated v)
    (ht : IsPreconnected d.surface) (ho : Orders M θ) :
    ∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e ∈ data d S, Classified e B M θ h := by
  let J : Sheet v d S ∅ Λ := ⟨T,empty_subset _,by simp⟩
  have hm := Zoom.m_pos ho
  obtain ⟨c,hc,hfloor⟩ := positive J hv
  filter_upwards [J.converse_single hv ho] with B hB
  obtain ⟨C,hC,ha⟩ := T.automatic hv B ho
  filter_upwards [hB,ha,exist_upper J hv hm,hfloor,tiny hc hC hm,eventually_mem_nhdsWithin]
    with h hb hu hw hl hs hh
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨w,h₁,h₂⟩ := hw p hp
  refine ⟨w,h₁,(hb p hp w h₁.1 h₂).2.1,fun u hmem => ?_⟩
  obtain ⟨⟨D,⟨hd,hsign⟩,_⟩,he⟩ := hu _ ⟨p,hp,rfl⟩ _ hmem
  rcases label_cases (d := d) ht hd with rfl | heq
  · left
    apply same_upper _ h₁
    apply upper_of_floor (J.geom hp) hmem.1 (mul_pos hc (show 0 < h from hh))
    intro x hx
    have hg : |(u-baseR d ∅ Λ p h) x| ≤ c*h := (he ∅ hd hsign x hx).trans hs
    rw [Pi.sub_apply] at hg
    change c*h ≤ u x - p x
    linarith only [hl p hp x hx,(abs_le.mp hg).1]
  right
  rw [heq] at hd hsign
  exact ⟨hd,hmem,hsign⟩

end Corner.ShellUpper
